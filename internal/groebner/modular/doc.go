// Package modular computes the reduced Gröbner basis over Q of an ideal given by integer
// polynomials, from reduced Gröbner bases modulo word-sized primes. The modular solver is passed in
// as a function, so the package does not depend on any particular GF(p) engine.
//
// # Mathematics
//
// Pauer (On Lucky Ideals for Gröbner Basis Computations, JSC 14 (1992)), Def 4.1 and Remark 4.1
// (p.474): a prime p is lucky for I iff it is coprime to every leading coefficient of the reduced
// Gröbner basis of I over Z; Remark 4.2 (p.474): over a domain only finitely many primes are
// unlucky. Prop 6.1 (p.481): for a lucky p the reduced basis G over Q has denominators prime to p,
// and G mod p is the reduced basis modulo p, with the same leading monomials. Remark 6.4 (p.481):
// so G can be recovered from its images modulo enough lucky primes by the Chinese remainder
// theorem and Farey fractions. The converse is NOT claimed anywhere: equal leading monomials do not
// prove a prime lucky.
//
// The control flow is Idrees, Pfister, Steidel (Parallelization of modular algorithms, JSC 46
// (2011)), Algorithm 1 modStd with deleteUnluckyPrimesSB and pTestSB (p.675): solve modulo many
// primes in parallel, keep the class of primes whose bases have the most common leading-monomial
// sequence (a heuristic), lift that class by CRT and rational reconstruction, and accept the lift
// only if it equals the reduced basis modulo a further prime that was not used in the lift.
//
//   - CRT: Modern Computer Algebra (von zur Gathen, Gerhard), §5.4, in the incremental form
//     x ← x + M·((r − x)·M⁻¹ mod p), one prime at a time.
//   - Rational reconstruction: MCA §5.10, Theorem 5.26, with numerator and denominator bounded by
//     N = floor(sqrt((M−1)/2)), so that 2N² < M and a solution is unique (the bound of Arnold,
//     Modular algorithms for computing Gröbner bases, JSC 35 (2003), p.415).
//
// # What the result is, and is not
//
// THE RESULT IS CHECKED PROBABILISTICALLY, NOT PROVED. Basis returns a candidate that agrees with
// the reduced basis modulo every prime of its class and modulo one fresh prime. Nothing here proves
// that it is the reduced basis over Q:
//
//   - IPS Theorem 2.4 (p.676), which would certify a candidate G from LM(G) = LM(G_p) plus the
//     exact checks "G is a Gröbner basis of ⟨G⟩" and "I ⊆ ⟨G⟩", is FALSE for non-homogeneous
//     input. Counterexample: F = {y + x, y + (p+1)x − 1}. Over Q, I = ⟨y + x, px − 1⟩ is a point,
//     but I_p = ⟨1⟩, and G = {1} passes every hypothesis of the theorem.
//   - Arnold's certificate, Thm 7.1 (p.416), holds only for homogeneous ideals.
//
// Basis performs neither exact check over Q (they can cost far more than everything else: IPS
// Table 1, p.682). A wrong answer needs either a majority class of unlucky primes that all agree
// with each other and with the test prime, or a reconstruction that is wrong yet matches the test
// prime in every coefficient.
//
// # Learning and replaying
//
// With Options.Learn, the first prime is solved in full while the computation is recorded, and the
// later primes are solved by replaying it, which is several times faster (on one thread, katsura9
// over Q takes 4 s instead of 28 s). A replay does not check one thing: that the steps which gave
// nothing modulo the learning prime give nothing modulo the new one. replay.go explains the
// consequence and the safeguards: the test prime is always solved in full, a test prime with other
// leading monomials than the candidate turns the replays off for the rest of the run, and a replay
// that fits no prime twice in a row is learned anew. With replays, a wrong answer needs a learning
// prime that drops an element and a test prime that is unlucky in the same way, so this check is
// weaker than the one above in that respect; it is probabilistic either way.
//
// # Deviations, documented at the point of use
//
//   - A test prime must not divide any input coefficient, as pTestSB requires (IPS p.675); the
//     brief asked only that it not divide a denominator of the candidate. Without this rule an
//     input such as {x + p1·p2, x·y} (Pauer Example 4, p.476) is answered {x} when the primes come
//     as p1, p2, … one at a time: both are unlucky in the same way.
//   - Before the Euclidean algorithm of Thm 5.26, a coefficient is tried against the common
//     denominator D of the already reconstructed coefficients of its element (see reconstruct.go).
//   - A coefficient that has been reconstructed is cached and checked against each later prime
//     instead of being reconstructed again (see crt.go).
//   - A prime that divides the denominator of a cached coefficient is not folded in (see
//     withoutDenominatorDivisors in crt.go): if the coefficient is right, the prime is unlucky by
//     Pauer Prop 6.1 (p.481). The sources do not say what to do with such a prime.
//   - The solver's answer is checked for its shape (monic, sorted, nonempty), not for reducedness.
//
// A class can contain an unlucky prime with the right leading monomials only if that prime divides
// a denominator of G. (Derived here, not stated in the sources: if p divides no denominator, G is
// a monic Gröbner basis over Z_(p), so by Pauer Prop 4.1 (pp.474-475) G mod p is a Gröbner basis of
// the image Ī of I ∩ Z_(p)[x]; since I_p ⊆ Ī, LM(G_p) = LM(G) forces I_p = Ī and G_p = G mod p.)
// Such a prime is held out once a coefficient whose denominator it divides is cached (above). One
// that enters the class earlier keeps that coefficient from ever reconstructing to its true value,
// and Basis then fails after Options.MaxPrimes primes rather than answer. This is rare (a random
// prime in (2^30, 2^31) divides d(G) with probability about k/5·10^7, k the number of prime
// factors of d(G) in that range) but expensive when it happens, and the sources give no remedy
// (IPS has no handling of a failed reconstruction, p.675).
// The known remedy, error-tolerant rational reconstruction (Böhm, Decker, Fieker, Pfister, The
// use of bad primes in rational reconstruction, Math. Comp. 84 (2015)), is not in the repository
// and is not implemented.
package modular
