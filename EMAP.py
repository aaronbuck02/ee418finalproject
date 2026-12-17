"""
EE 418 Autumn 2026 Project: Attacks on RFID Mutual Authentication
EMAP (Efficient Mutual Authentication Protocol) oracle and attack.

All values (ID, IDP, K1..K4, n1, n2, A..E) are stored as Python ints that
represent k-bit strings. Bit 1 is the most significant bit, matching the
handout's notation (ID)_{1:48} = upper half, (ID)_{49:96} = lower half.
"""

import random


class EMAPoracle:
    """Simulates an EMAP tag/reader pair sharing IDP, ID and keys K1..K4.

    Functions protocolRun1, impersonate_reader and verifyID simulate the
    tag's behavior in the EMAP protocol.
    """

    def __init__(self, k=96, seed=None):
        """Create a new tag with random ID, IDP and keys K1..K4.

        Args:
            k: Key length in bits. Must be a multiple of 4 so that Fp and the
               ID halves in the key update fit exactly (k/2 + k/4 + k/4 = k).
               The handout uses k = 96.
            seed: Optional seed so a given tag can be generated again.
        """
        if k <= 0 or k % 4 != 0:
            raise ValueError("k must be a positive multiple of 4")

        self.k = k
        self.mask = (1 << k) - 1          # for keeping values to k bits
        self.rng = random.Random(seed)

        # Shared secrets between tag and reader
        self._ID = self.rng.getrandbits(k)   # static secret, never updated
        self._IDP = self.rng.getrandbits(k)  # index pseudonym, updated each run
        self._K1 = self.rng.getrandbits(k)
        self._K2 = self.rng.getrandbits(k)
        self._K3 = self.rng.getrandbits(k)
        self._K4 = self.rng.getrandbits(k)

        # Counters for the experiments in Questions 1 and 2
        self.num_protocol_runs = 0       # calls to protocolRun1
        self.num_impersonations = 0      # calls to impersonate_reader

    # ------------------------------------------------------------------
    # Helpers
    # ------------------------------------------------------------------
    def Fp(self, x):
        """Split k-bit x into 4-bit blocks and XOR the bits of each block.

        Returns a (k/4)-bit int, e.g. Fp(1011 0110 1000) = 101.
        """
        fp = 0
        for i in range(self.k // 4):
            # get the block
            block = (x >> (4 * i)) & 0xF
            # do the XOR of the bits in the block
            block = bin(block).count('1') % 2
            # set the corresponding bit in fp
            fp |= (block << i)
        return fp
    
    def _advance_state(self, n1, n2):
        # Step 6: Update keys
        half = self.k // 2
        quarter = self.k // 4
        id_hi = self._ID >> half
        id_lo = self._ID & ((1 << half) - 1)

        k1, k2, k3, k4 = self._K1, self._K2, self._K3, self._K4
        p1, p2, p3, p4 = (self.Fp(key) for key in (k1, k2, k3, k4))

        self._IDP ^= n2 ^ k1
        self._K1 = k1 ^ n2 ^ ((id_hi << half) | (p4 << quarter) | p3)
        self._K2 = k2 ^ n2 ^ ((p1 << (half + quarter)) | (p4 << half) | id_lo)
        self._K3 = k3 ^ n1 ^ ((id_hi << half) | (p4 << quarter) | p2)
        self._K4 = k4 ^ n1 ^ ((p3 << (half + quarter)) | (p1 << half) | id_lo)
    
    # ------------------------------------------------------------------
    # Protocol
    # ------------------------------------------------------------------
    def protocolRun1(self):
        """Run one honest EMAP session between the reader and the tag.

        Returns:
            (outStruct, oracle) where outStruct is a dict holding the
            eavesdropped messages 'IDP', 'A', 'B', 'C', 'D' and 'E', and
            oracle is this EMAPoracle after the key update.
        """
        outStruct = {}
        # Step 1: Reader -> Tag: "Hello" (powers the tag; carries no data)

        # Step 2: Tag -> Reader: IDP
        IDP = self._IDP
        outStruct['IDP'] = IDP
        
        # Step 3: Reader -> Tag: A, B, C
        ID = self._ID
        K1 = self._K1
        K2 = self._K2
        K3 = self._K3
        K4 = self._K4
        n1 = self.rng.getrandbits(self.k)
        n2 = self.rng.getrandbits(self.k)
        A = (IDP ^ K1 ^ n1)
        B = ((IDP | K2) ^ n1)
        C = (IDP ^ K3 ^ n2)
        
        outStruct['A'] = A
        outStruct['B'] = B
        outStruct['C'] = C

        # Step 4: Tag -> Reader: D, E
        n1_prime = (A ^ IDP ^ K1)
        n2_prime = (C ^ IDP ^ K3)
        
        if B != ((IDP | K2) ^ n1_prime):
            raise ValueError("Tag rejects B authentication")
        
        
        D = ((IDP & K4) ^ n2_prime)
        E = ((IDP & n1_prime) | n2_prime) ^ ID ^ K1 ^ K2 ^ K3 ^ K4
        
        outStruct['D'] = D
        outStruct['E'] = E
            
        # Step 5: Authenticate, get ID
        if D != ((IDP & K4) ^ n2) & self.mask:
            raise ValueError("Reader rejects D authentication")
        
        ID_recovered = E ^ ((IDP & n1) | n2) ^ K1 ^ K2 ^ K3 ^ K4
        
        if ID_recovered != ID:
            raise ValueError("ID authentication failed")
        
        
        self.num_protocol_runs += 1
        return (outStruct, self)


    def impersonate_reader(self, A, B, C):
        """Send adversary-chosen A, B, C to the tag (Stage 2, Sec. 3.2 of [4]).

        Returns:
            (D, E, oracle): the tag's response and the updated oracle.
            D and E are None if the tag rejects B.
        """
        
        # Step 4: Tag Verification and Reply
        IDP = self._IDP
        K1 = self._K1
        K2 = self._K2
        K3 = self._K3
        K4 = self._K4
        
        
        # Tag: estimates of n1, n2
        n1_prime = (A ^ IDP ^ K1)
        n2_prime = (C ^ IDP ^ K3)

        # Tag: verification
        if B != ((IDP | K2) ^ n1_prime):
            return (None, None, self)

        
        # Tag: send D || E'
        D = ((IDP & K4) ^ n2_prime)
        E = ((IDP & n1_prime) | n2_prime) ^ self._ID ^ K1 ^ K2 ^ K3 ^ K4
        
        self._advance_state(n1_prime, n2_prime)
        
        self.num_impersonations += 1
        return (D, E, self)
        

    def verifyID(self, ID):
        """Return 1 if ID is the tag's true ID, otherwise 0."""
        if ID == self._ID:
            return 1
        else:
            return 0


def EMAP_attack(oracle):
    """Recover the tag's secret ID by attacking an EMAPoracle.

    May call oracle.protocolRun1, oracle.impersonate_reader and
    oracle.verifyID only.

    Returns:
        The recovered ID as a k-bit int.
    """
    # 1) INITIALIZATION
    # MITM: get A,B,C from the Reader and D,E from the Tag
    
    run1_outStruct, oracle = oracle.protocolRun1()
    
    
    
    # 2) ATTACK
    def attack(outStruct, oracle):
        
        IDP = outStruct['IDP']
        A = outStruct['A']
        B = outStruct['B']
        C = outStruct['C']
        D = outStruct['D']
        E = outStruct['E']
        
        # Stage 1: Get n2_phi and n1_tau from outStruct
        k = oracle.k
        tau = IDP & oracle.mask
        phi = ~IDP & oracle.mask
        
        # empty k bit ints: recovered bits of n1 and n2 (0 where still unknown)
        n1_tau = 0
        n2_prime = 0

        # tau: bit positions where IDP = 1. 
        n1_tau = (~B & oracle.mask) & tau

        # phi: bit positions where IDP = 0.
        n2_prime = D & phi
        
        # Stage 2: Get K1_tau, K3, K4_tau
        
        # Flip bits A and B in the tau positions to get A_prime and B_prime
        A_prime = A ^ tau
        B_prime = B ^ tau
        (D, E_prime, oracle) = oracle.impersonate_reader(A_prime, B_prime, C)
        
        
        # at each tau, if E != E_prime, then n2_tau = 0, else n2_tau = 1
        for i in range(k):
            if (tau >> i) & 1:  # only consider tau bits
                if ((E >> i) & 1) != ((E_prime >> i) & 1):
                    n2_prime |= (0 << i)
                else:
                    n2_prime |= (1 << i)
        
        # n2 and K3 recovered
        K3_prime = C ^ IDP ^ n2_prime
        K4_tau = (D ^ n2_prime) & tau
        K1_tau = (A ^ IDP ^ n1_tau) & tau
        return (outStruct, K1_tau, K3_prime, K4_tau, n1_tau, n2_prime, tau, phi)

    # Call N: Stages 1 - 3
    (run1_outStruct, K1_tau_n, K3_n, K4_tau_n, n1_tau_n, n2_n, tau, phi) = attack(run1_outStruct, oracle)
    
    IDP_n = run1_outStruct['IDP']
    A_n = run1_outStruct['A']
    B_n = run1_outStruct['B']
    
    # Stage 4, Part 1: Recover left part of ID from second protocol run, and right part(partial)
    
    # Get the IDP for n+1
    run2_outStruct, oracle = oracle.protocolRun1()
    
    IDP_n1 = run2_outStruct['IDP']
    A_n1 = run2_outStruct['A']
    B_n1 = run2_outStruct['B']
    
    # K1 Recovered
    K1_n = IDP_n1 ^ IDP_n ^ n2_n
    # n1 Recovered
    n1_n = A_n ^ IDP_n ^ K1_n
    K2_phi_n = (B_n ^ n1_n) & phi
    
    
    # Stage 4, Part 2: Re-run stages 1-3 to get necessary n+1 values for ID_R recovery
    
    (run2_outStruct, K1_tau_n1, K3_n1, K4_tau_n1, n1_tau_n1, n2_n1, tau_n1, phi_n1) = attack(run2_outStruct, oracle)
    
    # Get the IDP for n+1
    run3_outStruct, oracle = oracle.protocolRun1()
    
    IDP_n2 = run3_outStruct['IDP']
    A_n2 = run3_outStruct['A']
    B_n2 = run3_outStruct['B']
    
    # K1_n1 recovered
    K1_n1 = IDP_n2 ^ IDP_n1 ^ n2_n1
    # K1_n1 recovered
    n1_n1 = A_n1 ^ IDP_n1 ^ K1_n1
    K2_phi_n1 = (B_n1 ^ n1_n1) & phi_n1
    
    half = oracle.k // 2
    # ID_L recovered
    ID_L = (K1_n1 ^ K1_n ^ n2_n) >> half
    
    lower_half_mask = (1 << half) - 1
    
    ID_R_phi = (K2_phi_n1 ^ K2_phi_n ^ n2_n) & phi & phi_n1 & lower_half_mask
    ID_R_tau = (K4_tau_n1 ^ K4_tau_n ^ (n1_n ^ tau)) & tau & tau_n1 & lower_half_mask
    
    # ID_R recovered (partial)
    ID_R = ID_R_phi | ID_R_tau
    
    # get what bit places are recovered in the right half of ID
    ID_R_bits = (phi & phi_n1 & lower_half_mask) | (tau & tau_n1 & lower_half_mask)
    
    # bits recovered history for problem 2
    ID_masks = [0, 0, 0, 0, half + bin(ID_R_bits).count('1')]
    
    # Stage 4, Part 3: Keep running the protocol until all bits of ID_R are recovered
    
    prev_n2 = n2_n1
    prev_n1 = n1_n1
    prev_K2 = K2_phi_n1
    prev_K4_tau = K4_tau_n1
    prev_phi = phi_n1
    prev_tau = tau_n1
    
    curr_out = run3_outStruct
    curr_IDP = IDP_n2
    
    while(ID_R_bits & lower_half_mask) != lower_half_mask:
        # If the recovered right half is not complete, run the protocol again to get more bits
        (curr_out, K1_tau, K3, K4_tau, n1_tau, n2, tau, phi) = attack(curr_out, oracle)
        # impersonate query (inside attack) learns no new ID bit: repeat last count
        ID_masks.append(ID_masks[-1])

        next_out, oracle = oracle.protocolRun1()
        next_IDP = next_out['IDP']
        

        
        K1 = next_IDP ^ curr_IDP ^ n2
        n1 = curr_out['A'] ^ curr_IDP ^ K1
        K2 = (curr_out['B'] ^ n1) & phi
        
        n1_probe_prev = prev_n1 ^ prev_tau
        phi_ov = prev_phi & phi & lower_half_mask
        tau_ov = prev_tau & tau & lower_half_mask
        
        ID_R_phi |= (K2 ^ prev_K2 ^ prev_n2) & phi_ov
        ID_R_tau |= (K4_tau ^ prev_K4_tau ^ n1_probe_prev) & tau_ov
        
        ID_R |= (ID_R_phi | ID_R_tau)
        ID_R_bits |= (phi & prev_phi & lower_half_mask) | (tau & prev_tau & lower_half_mask)
        ID_masks.append(half + bin(ID_R_bits).count('1'))
        
        
        prev_n2 = n2
        prev_n1 = n1
        prev_K2 = K2
        prev_K4_tau = K4_tau
        prev_phi = phi
        prev_tau = tau
        
        curr_out = next_out
        curr_IDP = next_IDP
    
    ID = (ID_L << half) | ID_R
    
    if (oracle.verifyID(ID)):
        return ID, ID_masks
    else:
        raise ValueError("ID authentication failed")
        

if __name__ == "__main__":
    oracle = EMAPoracle(k=96, seed=0)
    print(f"Created EMAP tag with k = {oracle.k}")
