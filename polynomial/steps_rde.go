package polynomial

import (
	"fmt"
	"strings"
)

// The derivation record of the Risch differential equation driver (Bronstein Ch.6, box p.181) and
// of IntegrateHyperexponentialPolynomial (Ch.5, box p.162) for steps mode
// (Ferratica-2tlmv, "steps-2c"). A derivation run gives the fields a *stepRecorder; every
// record point below is reached with a nil step (and so allocates and formats nothing) in the
// shipped run: each helper returns at once on a nil step, and callers pass raw values, never
// formatted text. Theorems and pages come from docs/steps_mode/bronstein_theorem_map.md (T8, E1-E9).

func init() {
	stepsBoxSummaries["RischDE"] = "Dy + f·y = g with y in k(t), five steps: q <- WeakNormalizer(f), f̄ <- f - Dq/q, ḡ <- q·g; " +
		"(a, b, c, h) <- RdeNormalDenominator(f̄, ḡ) (no solution if e_n does not divide d_n·h²); the special denominator " +
		"(RdeSpecialDenomExp / RdeSpecialDenomTan, none for a primitive t); the degree bound n of RdeBoundDegreePrim / " +
		"Base / Exp / NonLinear; (b̄, c̄, m, α, β) <- SPDE(a, b, c, n); then solve Dh + b̄·h = c̄ with deg h <= m. (p.181)"
	stepsBoxSummaries["WeakNormalizer"] = "(d_n, d_s) <- SplitFactor(denominator f); g <- gcd(d_n, d d_n/dt); d* <- d_n/g; " +
		"d_1 <- d*/gcd(d*, g); (a, b) <- ExtendedEuclidean(denominator(f)/d_1, d_1, numerator f); n_1, ..., n_s <- the positive " +
		"integer roots of resultant_t(a - z·Dd_1, d_1); return the product of gcd(a - n_i·Dd_1, d_1)^n_i. (p.183)"
	stepsBoxSummaries["RdeNormalDenominator"] = "(d_n, d_s) <- SplitFactor(denominator f); (e_n, e_s) <- SplitFactor(denominator g); " +
		"p <- gcd(d_n, e_n); h <- gcd(e_n, de_n/dt)/gcd(p, dp/dt); if e_n does not divide d_n·h² there is no solution; " +
		"else return (d_n·h, d_n·h·f - d_n·Dh, d_n·h²·g, h). (p.185)"
	stepsBoxSummaries["RdeBoundDegreeBase"] = "n <- max(0, d_c - max(d_b, d_a - 1)); if d_b = d_a - 1 and m = -lc(b)/lc(a) is an " +
		"integer then n <- max(0, m, d_c - d_b). (p.199)"
	stepsBoxSummaries["RdeBoundDegreeExp"] = "n <- max(0, d_c - max(d_b, d_a)); if d_a = d_b and -lc(b)/lc(a) = m·Dt/t + Dz/z with " +
		"m in Z and z in k* then n <- max(n, m). (p.200)"
	stepsBoxSummaries["SPDE"] = "If n < 0: return (0, 0, 0, 0, 0) if c = 0, else no solution. g <- gcd(a, b); if g does not " +
		"divide c there is no solution; divide a, b, c by g. If deg a = 0 return (b/a, c/a, n, 1, 0). Else (r, z) <- " +
		"ExtendedEuclidean(b, a, c) and (b̄, c̄, m, α, β) <- SPDE(a, b + Da, z - Dr, n - deg a); return " +
		"(b̄, c̄, m, a·α, a·β + r). (p.203)"
	stepsBoxSummaries["PolyRischDENoCancel1"] = "While c is not 0: m <- deg c - deg b; if n < 0, m < 0 or m > n there is no " +
		"solution; p <- (lc c/lc b)·t^m; q <- q + p; n <- m - 1; c <- c - Dp - b·p. (p.208)"
	stepsBoxSummaries["PolyRischDENoCancel2"] = "While c is not 0: m <- 0 if n = 0, else deg c - δ(t) + 1; if n < 0, m < 0 or m > " +
		"n there is no solution; if m > 0: p <- (lc c/(m·λ(t)))·t^m; else if deg b is not deg c there is no solution, if " +
		"deg b = 0 return (q, b, c) (an equation over k), else p <- lc c/lc b; then q <- q + p, n <- m - 1 (-1 in the " +
		"last case), c <- c - Dp - b·p. (p.209)"
	stepsBoxSummaries["IntegrateHyperexponentialPolynomial"] = "q <- 0, β <- 1; for i from ν_t(p) to -ν_∞(p), i not 0: a <- " +
		"coefficient(p, t^i); v <- RischDE(i·Dt/t, a); if there is no solution β <- 0 (the integral is not elementary), " +
		"else q <- q + v·t^i. Then p - Dq lies in k. (p.162)"
}

// innermost returns the innermost open step, or nil.
func (r *stepRecorder) innermost() *DerivationStep {
	if r == nil || len(r.open) == 0 {
		return nil
	}
	return r.open[len(r.open)-1]
}

// stepVal is a recorded value in tower variables.
func stepVal(x any) FieldValue { return FieldValue{Tower: fmt.Sprint(x)} }

// provenCertificate is the driver's certificate for a proved "no solution". Every decided site
// names its test, so the fallback is never expected to run; it exists so that a proof is never
// reported without one.
func (d *rdeDriver) provenCertificate() *NoSolutionCertificate {
	if d.cert != nil {
		return d.cert
	}
	return newNoSolution("RischDE (Bronstein p.181)", "page not in the map: the deciding site did not record its test",
		"Dy + f*y = g was decided to have no solution")
}

// isBaseCase reports D = d/dt over a field of constants (the book's "base case", RdeBoundDegreeBase).
func (d *rdeDriver) isBaseCase() bool {
	dt := d.D.VarDeriv[d.t]
	return d.k != nil && d.k.constant && dt != nil && dt.IsOne()
}

// baseCaseFaithful: the base case in a faithful (steps-mode) run, which follows the book's boxes
// for it (RdeBoundDegreeBase p.199, PolyRischDENoCancel1 p.208) where the shipped run uses its
// primitive-monomial code. Both give the same solutions.
func (d *rdeDriver) baseCaseFaithful() bool { return d.field.isFaithful() && d.isBaseCase() }

// baseCaseNoCancel1: PolyRischDENoCancel1 applies to b != 0 whenever D = d/dt (p.208).
func (d *rdeDriver) baseCaseNoCancel1(b *PolyOverField) bool {
	return d.baseCaseFaithful() && !b.IsZero()
}

// boundBox names the degree-bound box of the monomial and its page.
func (d *rdeDriver) boundBox() (name, page, lemma string) {
	switch {
	case d.info.Type == MonomialTypePrimitive && d.baseCaseFaithful():
		return "RdeBoundDegreeBase", "p.199", "Corollary 6.3.1, p.199"
	case d.info.Type == MonomialTypePrimitive:
		return "RdeBoundDegreePrim", "p.198", "Lemmas 6.3.2 and 6.3.3, pp.194-197"
	case d.info.Type == MonomialTypeHyperexponential:
		return "RdeBoundDegreeExp", "p.200", "Lemma 6.3.4, p.200"
	}
	return "RdeBoundDegreeNonLinear", "p.201", "Lemma 6.3.5, p.201"
}

// coefficientSystemCertificate names the degree bound of the monomial t in the certificate of an
// inconsistent coefficient system.
func (d *rdeDriver) coefficientSystemCertificate(n int) *NoSolutionCertificate {
	_, _, lemma := d.boundBox()
	if d.k.base {
		lemma += fmt.Sprintf(" and the injectivity of q -> A·D%s·dq/d%s + B·q in that degree", d.t, d.t)
	}
	return coefficientSystemCertificate(lemma, n)
}

// boundTheorem is the certificate's citation of the degree bound that produced n.
func (d *rdeDriver) boundTheorem() string {
	name, page, _ := d.boundBox()
	return name + ", " + page
}

// --- the five steps -------------------------------------------------------------------------

// stepWeak is step 1a: WeakNormalizer (p.183). It returns q and f-bar, g-bar of Theorem 6.1.1.
func (d *rdeDriver) stepWeak(f, g *RationalFunc) (*PolyOverField, *RationalFunc, *RationalFunc, error) {
	rec := d.field.recorder()
	s := rdeBeginWeak(rec, f)
	defer rec.End(s)
	qw, err := d.weakNormalizer(f)
	if err != nil {
		return nil, nil, nil, err
	}
	qwRF, err := PolyOverFieldToRationalFuncMultivariate(qw)
	if err != nil {
		return nil, nil, nil, err
	}
	fBar, gBar := f, g
	if qw.Degree() > 0 {
		dqw, err := d.D.DerivPolyOverField(qw)
		if err != nil {
			return nil, nil, nil, err
		}
		dqwRF, err := PolyOverFieldToRationalFuncMultivariate(dqw)
		if err != nil {
			return nil, nil, nil, err
		}
		fBar = f.Sub(dqwRF.Div(qwRF)).Simplify()
		gBar = g.Mul(qwRF).Simplify()
	}
	rdeEndWeak(s, qw, fBar, gBar)
	return qw, fBar, gBar, nil
}

func rdeBeginWeak(rec *stepRecorder, f *RationalFunc) *DerivationStep {
	if rec == nil {
		return nil
	}
	s := rec.Begin("rde.weak", StepAlgorithm{Name: "WeakNormalizer", Box: "Bronstein p.183"})
	s.Why = "step 1 of p.181: the bound on the normal denominator needs f weakly normalized, so first remove the " +
		"simple poles of f whose residue is a positive integer"
	s.Justify = Justification{
		Theorem: "Theorem 6.1.1, pp.182-183",
		Guarantees: "one can compute q in k[t] such that f̄ = f - Dq/q is weakly normalized and " +
			"Dy + fy = g holds exactly when Dz + f̄·z = q·g holds for z = q·y",
	}
	s.AddInput("f", stepVal(f))
	return s
}

func rdeEndWeak(s *DerivationStep, qw *PolyOverField, fBar, gBar *RationalFunc) {
	if s == nil {
		return
	}
	if qw.Degree() <= 0 {
		s.AddWork("f is weakly normalized (q = 1)", "")
		return
	}
	s.AddOutput("q", stepVal(qw))
	s.AddOutput("f̄ = f - Dq/q", stepVal(fBar))
	s.AddOutput("ḡ = q·g", stepVal(gBar))
}

// stepNormal is step 1b: RdeNormalDenominator (p.185).
func (d *rdeDriver) stepNormal(fBar, gBar *RationalFunc) (*RdeNormalDenominatorResult, error) {
	rec := d.field.recorder()
	s := rdeBeginNormal(rec, fBar, gBar)
	defer rec.End(s)
	nd, err := RdeNormalDenominatorWithField(fBar, gBar, d.D, d.t, d.field)
	rdeEndNormal(s, nd, err, d.decided())
	return nd, err
}

func rdeBeginNormal(rec *stepRecorder, fBar, gBar *RationalFunc) *DerivationStep {
	if rec == nil {
		return nil
	}
	s := rec.Begin("rde.normal", StepAlgorithm{Name: "RdeNormalDenominator", Box: "Bronstein p.185"})
	s.Why = "step 1 of p.181: bound the normal part of the denominator of y"
	s.Justify = Justification{
		Theorem: "Theorem 6.1.2, p.184 and Corollary 6.1.1, p.185",
		Guarantees: "for weakly normalized f, y·h lies in k<t> with h = gcd(e_n, de_n/dt)/gcd(p, dp/dt), so q = y·h solves " +
			"d_n·h·Dq + (d_n·h·f - d_n·Dh)·q = d_n·h²·g; and a solution in k(t) exists only if e_n divides d_n·h²",
	}
	s.Failure = "e_n not dividing d_n·h² would prove that Dy + fy = g has no solution in k(t) (Corollary 6.1.1(ii), p.185)"
	s.AddInput("f̄", stepVal(fBar))
	s.AddInput("ḡ", stepVal(gBar))
	return s
}

func rdeEndNormal(s *DerivationStep, nd *RdeNormalDenominatorResult, err error, weaklyNormalized bool) {
	if s == nil || err != nil || nd == nil {
		return
	}
	hyp := Hypothesis{Statement: "f̄ is weakly normalized (Definition 6.1.1, p.181)", Holds: weaklyNormalized,
		Evidence: "f̄ = f - Dq/q from WeakNormalizer (Theorem 6.1.1)"}
	if !weaklyNormalized {
		hyp.Evidence = "the positive integer roots of the resultant of WeakNormalizer were not all determined"
	}
	s.Justify.Hypotheses = append(s.Justify.Hypotheses, hyp)
	s.AddWork("d_n", stepVal(nd.DN).Tower)
	s.AddWork("d_s", stepVal(nd.DS).Tower)
	s.AddWork("e_n", stepVal(nd.EN).Tower)
	s.AddWork("e_s", stepVal(nd.ES).Tower)
	s.AddWork("p = gcd(d_n, e_n)", stepVal(nd.P).Tower)
	s.AddWork("h = gcd(e_n, de_n/dt)/gcd(p, dp/dt)", stepVal(nd.H).Tower)
	if nd.NoSolution {
		s.AddWork("no solution", nd.Certificate.String())
		return
	}
	s.AddOutput("a = d_n·h", stepVal(nd.A))
	s.AddOutput("b = d_n·h·f̄ - d_n·Dh", stepVal(nd.B))
	s.AddOutput("c = d_n·h²·ḡ", stepVal(nd.C))
	s.AddOutput("h", stepVal(nd.H))
}

// stepSpecial is step 2: the special part of the denominator (Sect. 6.2).
func (d *rdeDriver) stepSpecial(nd *RdeNormalDenominatorResult) (A, B, C, hs *PolyOverField, err error) {
	rec := d.field.recorder()
	s := rdeBeginSpecial(rec, d, nd)
	defer rec.End(s)
	A, B, C, hs, err = d.specialDenominator(nd.A, nd.B, nd.C, s)
	if err == nil {
		rdeEndSpecial(s, A, B, C, hs)
	}
	return A, B, C, hs, err
}

func rdeBeginSpecial(rec *stepRecorder, d *rdeDriver, nd *RdeNormalDenominatorResult) *DerivationStep {
	if rec == nil {
		return nil
	}
	name, box, theorem := "RdeSpecialDenominator", "Bronstein Sect. 6.2", "Lemma 6.2.1, p.187"
	switch {
	case d.info.Type == MonomialTypeHyperexponential:
		name, box, theorem = "RdeSpecialDenomExp", "Bronstein p.190", "Lemma 6.2.1, p.187; Lemmas 6.2.2 and 6.2.3, p.189"
	case d.info.Type == MonomialTypeHypertangent && !d.info.IsHyperbolic:
		name, box, theorem = "RdeSpecialDenomTan", "Bronstein p.192", "Lemma 6.2.1, p.187; Lemma 6.2.4, p.191"
	case d.info.Type == MonomialTypePrimitive:
		box = "Bronstein p.188"
	}
	s := rec.Begin("rde.special", StepAlgorithm{Name: name, Box: box})
	s.Why = "step 2 of p.181: bound the order of a solution at the special polynomial p of the monomial"
	s.Justify = Justification{
		Theorem: theorem,
		Guarantees: "for p = t (resp. t²+1) every solution q in k<t> of a·Dq + b·q = c has order at least n at p, so " +
			"r = q·p^(-n) lies in k[t] and solves A·Dr + B·r = C",
	}
	s.AddInput("a", stepVal(nd.A))
	s.AddInput("b", stepVal(nd.B))
	s.AddInput("c", stepVal(nd.C))
	return s
}

// rdeRecordSpecial records the orders n_b, n_c, n, N of the Exp and Tan boxes (pp.190, 192).
func rdeRecordSpecial(s *DerivationStep, res *RdeSpecialDenomResult, dec rdeDecision, reason string) {
	if s == nil || res == nil {
		return
	}
	if res.HasOrders {
		s.AddWork("n_b = ν_p(b)", fmt.Sprint(res.NB))
		s.AddWork("n_c = ν_p(c)", fmt.Sprint(res.NC))
		s.AddWork("n = min(0, n_c - min(0, n_b)), then min(n, m) if the cancellation test gives m", fmt.Sprint(res.N))
		s.AddWork("N = max(0, -n_b, n - n_c)", fmt.Sprint(res.NCap))
	}
	if dec != rdeSolved {
		s.AddWork("the cancellation test is not decided", reason)
	}
}

func rdeEndSpecial(s *DerivationStep, A, B, C, hs *PolyOverField) {
	if s == nil {
		return
	}
	s.AddOutput("A", stepVal(A))
	s.AddOutput("B", stepVal(B))
	s.AddOutput("C", stepVal(C))
	s.AddOutput("h_s", stepVal(hs))
}

// stepBound is step 3: the degree bound (Sect. 6.3).
func (d *rdeDriver) stepBound(A, B, C *PolyOverField) (int, error) {
	rec := d.field.recorder()
	s := rdeBeginBound(rec, d, A, B, C)
	if s == nil {
		return d.degreeBound(A, B, C)
	}
	defer rec.End(s)
	d.boundS = s
	defer func() { d.boundS = nil }()
	n, err := d.degreeBound(A, B, C)
	if err == nil {
		s.AddOutput("n", stepVal(n))
	}
	return n, err
}

func rdeBeginBound(rec *stepRecorder, d *rdeDriver, A, B, C *PolyOverField) *DerivationStep {
	if rec == nil {
		return nil
	}
	name, page, lemma := d.boundBox()
	s := rec.Begin("rde.bound", StepAlgorithm{Name: name, Box: "Bronstein " + page})
	s.Why = "step 3 of p.181: bound the degree of a polynomial solution q of a·Dq + b·q = c"
	s.Justify = Justification{
		Theorem:    "Lemma 6.3.1, p.193; " + lemma,
		Guarantees: "every solution q in k[t] of a·Dq + b·q = c has degree at most n",
	}
	s.AddInput("a", stepVal(A))
	s.AddInput("b", stepVal(B))
	s.AddInput("c", stepVal(C))
	return s
}

// rdeDegText prints a degree, -∞ for the zero polynomial.
func rdeDegText(deg int) string {
	if deg < -(1 << 20) {
		return "-∞"
	}
	return fmt.Sprint(deg)
}

func rdeNoteDegrees(s *DerivationStep, da, db, dc int) {
	if s == nil {
		return
	}
	s.AddWork("d_a, d_b, d_c", rdeDegText(da)+", "+rdeDegText(db)+", "+rdeDegText(dc))
}

// rdeNoteBoundFormula records the first line of RdeBoundDegreePrim.
func rdeNoteBoundFormula(s *DerivationStep, da, db, n int) {
	if s == nil {
		return
	}
	if db > da {
		s.AddWork("d_b > d_a: n = max(0, d_c - d_b)", fmt.Sprint(n))
	} else {
		s.AddWork("d_b <= d_a: n = max(0, d_c - d_a + 1)", fmt.Sprint(n))
	}
}

// rdeNoteBoundBaseFormula records the first line of RdeBoundDegreeBase.
func rdeNoteBoundBaseFormula(s *DerivationStep, n int) {
	if s != nil {
		s.AddWork("n = max(0, d_c - max(d_b, d_a - 1))", fmt.Sprint(n))
	}
}

func rdeNoteBoundExpFormula(s *DerivationStep, n int) {
	if s != nil {
		s.AddWork("n = max(0, d_c - max(d_b, d_a))", fmt.Sprint(n))
	}
}

func rdeNoteBoundNonLinearFormula(s *DerivationStep, delta, n int) {
	if s != nil {
		s.AddWork(fmt.Sprintf("n = max(0, d_c - max(d_a + δ - 1, d_b)) with δ = %d", delta), fmt.Sprint(n))
	}
}

// rdeNoteCancellation records one cancellation test of a degree-bound box and what it decided.
func rdeNoteCancellation(s *DerivationStep, test string, dec rdeDecision, m int, alpha func() *RationalFunc) {
	if s == nil {
		return
	}
	switch dec {
	case rdeSolved:
		s.AddWork(test, fmt.Sprintf("yes, m = %d (α = %v)", m, alpha()))
	case rdeDecidedNoSolution:
		s.AddWork(test, fmt.Sprintf("no (α = %v)", alpha()))
	default:
		s.AddWork(test, fmt.Sprintf("not decided (α = %v)", alpha()))
	}
}

// stepCoefficients decides A*Dq + B*q = C, deg(q) <= n, with constant coefficients by comparing
// coefficients in op*(dq/dt) + B*q = C, op = A*Dt (constantCoefficientOperator;
// Ferratica-g797, c9mey), in place of SPDE. When the system cannot be settled the step is
// discarded and SPDE runs.
func (d *rdeDriver) stepCoefficients(A, op, B, C *PolyOverField, n int) (*PolyOverField, bool, bool) {
	rec := d.field.recorder()
	s := rdeBeginSPDE(rec, A, B, C, n)
	defer rec.End(s)
	r, has, decided := solveConstantBaseRDEByCoefficients(op, B, C, d.t, n)
	if s != nil {
		if !decided {
			rec.Discard(s)
		} else {
			s.Deviation = "an equation with constant coefficients is solved by comparing coefficients instead of SPDE " +
				"(equivalent: the equation is K-linear in the coefficients of q)"
			if d.k.base {
				// Over K(x) the equation is A*dq/dx + L(q) = C, which is K-linear only once dq/dx = 0 is known.
				s.Deviation = "an equation over K(x) whose coefficients are constants is solved by comparing coefficients in " +
					"L(q) = C instead of SPDE (equivalent: L is injective in degree <= n, so every solution has constant coefficients)"
				s.AddWork(fmt.Sprintf("L(q) = (%v)·dq/d%s + (%v)·q", op, d.t, B),
					fmt.Sprintf("injective on the polynomials of degree <= %d in %s: rank %d at a rational point of the parameters", n, d.t, n+1))
			}
			if has {
				s.AddOutput("q", stepVal(r))
			} else {
				s.AddWork("no solution", d.coefficientSystemCertificate(n).String())
			}
		}
	}
	return r, has, decided
}

// stepSPDE is step 4: SPDE (p.203).
func (d *rdeDriver) stepSPDE(A, B, C *PolyOverField, n int) (*SPDEResult, error) {
	rec := d.field.recorder()
	s := rdeBeginSPDE(rec, A, B, C, n)
	defer rec.End(s)
	res, err := SPDEWithField(A, B, C, d.D, d.t, n, d.field)
	rdeEndSPDE(s, res, err)
	return res, err
}

func rdeBeginSPDE(rec *stepRecorder, A, B, C *PolyOverField, n int) *DerivationStep {
	if rec == nil {
		return nil
	}
	s := rec.Begin("rde.spde", StepAlgorithm{Name: "SPDE", Box: "Bronstein p.203"})
	s.Why = "step 4 of p.181: reduce a·Dq + b·q = c to an equation Dh + b̄·h = c̄ with leading coefficient 1"
	s.Justify = Justification{
		Theorem: "Theorem 6.4.1, p.202",
		Guarantees: "for gcd(a, b) = 1 and c = a·z + b·r with r = 0 or deg r < deg a, q solves a·Dq + b·q = c exactly when " +
			"h = (q - r)/a solves a·Dh + (b + Da)·h = z - Dr, with the degree bound lowered to n - deg a",
	}
	s.Failure = "n < 0 with c not 0, or gcd(a, b) not dividing c, would prove that there is no solution (Theorem 6.4.1)"
	s.AddInput("a", stepVal(A))
	s.AddInput("b", stepVal(B))
	s.AddInput("c", stepVal(C))
	s.AddInput("n", stepVal(n))
	return s
}

func rdeEndSPDE(s *DerivationStep, res *SPDEResult, err error) {
	if s == nil || err != nil || res == nil {
		return
	}
	if !res.HasSolution {
		s.AddWork("no solution", res.Certificate.String())
		return
	}
	s.AddOutput("b̄", stepVal(res.BBar))
	s.AddOutput("c̄", stepVal(res.CBar))
	if res.IsInfinite {
		s.AddOutput("m", FieldValue{Tower: "∞"})
	} else {
		s.AddOutput("m", stepVal(res.M))
	}
	s.AddOutput("α", stepVal(res.Alpha))
	s.AddOutput("β", stepVal(res.Beta))
}

// --- step 5 -------------------------------------------------------------------------------

// polyBox names the box of step 5 that runs for Dq + bq = c, deg q <= n, and its citation.
func (d *rdeDriver) polyBox(b, c *PolyOverField, n int) (name, box, theorem string) {
	b, c = d.reduce(b), d.reduce(c)
	delta := d.monomialDelta()
	const (
		lemma  = "Lemma 6.5.1, p.206"
		cancel = "Sect. 6.6, cancellation case (1), pp.211-213"
	)
	switch {
	case c.IsZero() || n < 0:
		return "PolyRischDE", "Bronstein pp.208-215", lemma + " and Sect. 6.6"
	case delta >= 2 && b.IsZero():
		return "PolyRischDENoCancel2", "Bronstein p.209", "Lemma 6.5.1(ii), p.206 with b = 0"
	case delta < 2 && d.baseCaseNoCancel1(b):
		return "PolyRischDENoCancel1", "Bronstein p.208", "Lemma 6.5.1(i), p.206 (D = d/dt)"
	case delta >= 2 || b.Degree() > 0:
		switch {
		case b.Degree() > max(0, delta-1):
			return "PolyRischDENoCancel1", "Bronstein p.208", "Lemma 6.5.1(i), p.206"
		case b.Degree() < delta-1:
			return "PolyRischDENoCancel2", "Bronstein p.209", "Lemma 6.5.1(ii), p.206"
		}
		return "PolyRischDENoCancel3", "Bronstein p.210", "Lemma 6.5.1(iii), p.206"
	case d.info.Type == MonomialTypeHyperexponential:
		return "PolyRischDECancelExp", "Bronstein p.213", cancel + "; equation (6.24)"
	}
	if b0 := getCoeffAtDegree(b, 0); b0 == nil || b0.IsZero() {
		return "integration in k[t]", "Bronstein p.211", "Lemma 6.3.2, p.194 (b = 0, Sect. 5.12)"
	}
	return "PolyRischDECancelPrim", "Bronstein p.212", "Sect. 6.6, cancellation case (1), pp.211-212; equation (6.23)"
}

func rdeBeginPoly(d *rdeDriver, b, c *PolyOverField, n int) *DerivationStep {
	rec := d.field.recorder()
	if rec == nil {
		return nil
	}
	name, box, theorem := d.polyBox(b, c, n)
	s := rec.Begin("rde.poly", StepAlgorithm{Name: name, Box: box})
	s.Why = "step 5 of p.181: solve Dq + b·q = c for q in k[t] with deg q <= n"
	s.Justify = Justification{
		Theorem:    theorem,
		Guarantees: "the box either returns a solution q of degree at most n or proves that there is none",
	}
	s.Failure = "a failed degree test of the box would prove that there is no solution q of degree at most n"
	s.AddInput("b", stepVal(b))
	s.AddInput("c", stepVal(c))
	s.AddInput("n", stepVal(n))
	return s
}

func rdeEndPoly(s *DerivationStep, q *PolyOverField, dec rdeDecision, cert *NoSolutionCertificate, err error) {
	if s == nil || err != nil {
		return
	}
	switch dec {
	case rdeSolved:
		s.AddOutput("q", stepVal(q))
	case rdeDecidedNoSolution:
		s.AddWork("no solution", cert.String())
	default:
		s.AddWork("not decided", "")
	}
}

// rdeNoteCoefficient records one coefficient equation Dy + b·y = c_i of a cancellation case and
// its solution.
func rdeNoteCoefficient(s *DerivationStep, t string, i int, b, c, sol *RationalFunc) {
	if s == nil {
		return
	}
	s.AddWork(fmt.Sprintf("coefficient of %s^%d: Dy + (%v)y = %v", t, i, b, c), fmt.Sprintf("y = %v", sol))
}

// rdeNoteIntegral records the in-field integration of the b = 0 cancellation case.
func rdeNoteIntegral(s *DerivationStep, w, p *PolyOverField) {
	if s != nil {
		s.AddWork(fmt.Sprintf("Dp = %v", w), fmt.Sprintf("p = %v", p))
	}
}

// noCancel1RowSink is the open "rde.poly" step, where PolyRischDENoCancel1 records its table rows
// (Example 6.5.1, p.208); nil when there is no recorder or no such step is open.
func noCancel1RowSink(field *DifferentialField) *DerivationStep {
	if s := field.recorder().innermost(); s != nil && s.ID == "rde.poly" {
		return s
	}
	return nil
}

// recordNoCancel1Row records one pass of the NoCancel1 loop in the book's table form.
func recordNoCancel1Row(s *DerivationStep, m int, p, q *PolyOverField, n int, c *PolyOverField) {
	if s == nil {
		return
	}
	s.AddWork("m, p, q, n, c", fmt.Sprintf("m = %d; p = %v; q = %v; n = %d; c = %v", m, p, q, n, c))
}

// --- root -------------------------------------------------------------------------------------

func rdeBeginRoot(rec *stepRecorder, d *rdeDriver, f, g *RationalFunc) *DerivationStep {
	if rec == nil {
		return nil
	}
	s := rec.Begin("rde", StepAlgorithm{Name: "RischDE", Box: "Bronstein p.181"})
	s.Why = "solve Dy + f·y = g for y in k(t) by the five steps of p.181: normal denominator, special denominator, " +
		"degree bound, SPDE, polynomial solutions"
	s.Justify = Justification{
		Theorem: "p.181, equation (6.1); Theorem 6.1.1 (pp.182-183), Theorem 6.1.2 (p.184), Lemma 6.3.1 (p.193), Theorem 6.4.1 (p.202), Lemma 6.5.1 (p.206)",
		Guarantees: "each step either proves that Dy + fy = g has no solution y in k(t) or reduces it to a polynomial " +
			"equation of bounded degree whose solutions give all the solutions y",
	}
	s.AddInput("f", stepVal(f))
	s.AddInput("g", stepVal(g))
	s.AddWork("t", fmt.Sprintf("%s, a %s monomial with δ(t) = %d", d.t, d.info.Type, d.monomialDelta()))
	return s
}

func rdeEndRoot(s *DerivationStep, y *RationalFunc, dec rdeDecision, reason string, cert *NoSolutionCertificate) {
	if s == nil {
		return
	}
	switch dec {
	case rdeSolved:
		s.AddOutput("y", stepVal(y))
	case rdeDecidedNoSolution:
		s.AddWork("no solution", cert.String())
	default:
		s.AddWork("not decided", reason)
	}
}

// --- IntegrateHyperexponentialPolynomial (box p.162) ----------------------------------------------

// rdeBeginExpPower opens the step of one power t^i (Bronstein p.162): i is the exponent, a the
// coefficient a_i in k and f = i*Dt/t (nil for i = 0).
func rdeBeginExpPower(rec *stepRecorder, i int, a, f *RationalFunc) *DerivationStep {
	if rec == nil {
		return nil
	}
	s := rec.Begin(fmt.Sprintf("exp.poly.i%d", i), StepAlgorithm{Name: "IntegrateHyperexponentialPolynomial", Box: "Bronstein p.162"})
	if i == 0 {
		s.Why = "the t^0 coefficient is integrated in k (the steps below)"
		s.Justify = Justification{
			Theorem: "IntegrateHyperexponential, p.163 (the algorithm leaves p - Dq = a_0 in k)",
			Guarantees: "the box p.162 treats the powers t^i with i != 0; the remaining part a_0 of the integrand lies in k " +
				"and is integrated there, one level down the tower",
		}
		s.AddInput("a_i", stepVal(a))
		return s
	}
	s.Justify = Justification{
		Theorem: "Theorem 5.9.1, pp.160-161",
		Guarantees: "∫a_i·t^i = v_i·t^i exactly when Dv_i + i·η·v_i = a_i has a solution v_i in k; when it has none, " +
			"the integral is not elementary over k(t)",
	}
	s.Why = "for each power t^i of p with i != 0, the coefficient v_i of q solves the Risch differential equation " +
		"Dv + i·(Dt/t)·v = a_i in k"
	s.AddInput("a_i", stepVal(a))
	if f != nil {
		s.AddWork("i·Dt/t", stepVal(f).Tower)
	}
	return s
}

// rdeExpPowerSolved records the solution v_i of a power's equation.
func rdeExpPowerSolved(s *DerivationStep, v *RationalFunc) {
	if s != nil {
		s.AddOutput("v_i", stepVal(v))
	}
}

// rdeExpPowerNoSolution records a proved "no solution" for a power.
func rdeExpPowerNoSolution(s *DerivationStep, cert *NoSolutionCertificate) {
	if s == nil {
		return
	}
	s.AddWork("no solution", cert.String())
}

// rdeExpPowerUndecided records that a power's equation was not decided.
func rdeExpPowerUndecided(s *DerivationStep, why error) {
	if s != nil {
		s.AddWork("not decided", strings.TrimSpace(fmt.Sprint(why)))
	}
}

// expPowerRate is i*Dt/t for the exponent i (nil for i = 0), where eta = Dt/t.
func expPowerRate(i int, eta *RationalFunc) *RationalFunc {
	if i == 0 || eta == nil {
		return nil
	}
	return NewRationalFuncFromInt(i).Mul(eta).Simplify()
}

// expPowerRateIn is expPowerRate with eta read from the derivation of field.
func expPowerRateIn(i int, field *DifferentialField, fieldVar string) *RationalFunc {
	if i == 0 || field == nil || field.DerivOp == nil {
		return nil
	}
	eta, err := LambdaT(field.DerivOp, fieldVar)
	if err != nil {
		return nil
	}
	return expPowerRate(i, eta)
}

// rdeEndLaurentPower closes the step of a power integrated by the Laurent fast path: acc holds what
// the power added (its solution v, or the proof that there is none).
func rdeEndLaurentPower(s *DerivationStep, acc *hyperexpLaurentAccumulator, wasElementary, ok bool) {
	if s == nil {
		return
	}
	switch {
	case !ok:
		s.AddWork("not decided", "the term was declined")
	case wasElementary && !acc.isElementary:
		rdeExpPowerNoSolution(s, acc.cert)
	case acc.lastY != nil:
		rdeExpPowerSolved(s, acc.lastY)
	}
}

// rdeEndCoupledPower closes the step of a power handled by the coupled integrator.
func rdeEndCoupledPower(s *DerivationStep, res *CoupledIntegrateResult, err error) {
	if s == nil {
		return
	}
	switch {
	case err != nil:
		rdeExpPowerUndecided(s, err)
	case res == nil:
		s.AddWork("not decided", "the coupled integrator returned no result")
	case !res.IsElementary && res.Certificate != nil:
		rdeExpPowerNoSolution(s, res.Certificate)
	case !res.IsElementary:
		s.AddWork("the coefficient is not integrable in k", "the coefficient field's integrator reports no elementary integral")
	case res.PolyPart != nil && !res.PolyPart.IsZero():
		s.AddOutput("v_i·t^i", stepVal(res.PolyPart))
	}
}
