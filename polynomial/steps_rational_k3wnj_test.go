package polynomial

import (
	"strings"
	"testing"
)

// Golden tests for the rational case of steps mode (Bronstein Ch.2; Ferratica-k3wnj). Each
// test reads the RECORDED values of a derivation run and compares them, as rational functions, with
// the values printed in Bronstein's examples (read off the rendered pages of
// Bronstein/PDFs/2 Integration of Rational Functions.pdf, printed = PDF page + 34). The code runs
// the quadratic Hermite reduction (box p.41) and the LRT box p.51 with its log arguments from the
// subresultant PRS; where a book example used another version, the test says which values are
// version-specific.

func k3Derivation(t *testing.T, expr string) *Derivation {
	t.Helper()
	rep, err := IntegrateSteps(expr, "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatalf("%s: %v", expr, err)
	}
	if rep.Derivation == nil || rep.Derivation.Verdict != DerivationElementary {
		t.Fatalf("%s: derivation %+v", expr, rep.Derivation)
	}
	return rep.Derivation
}

// k3Steps returns every recorded step with the given ID, depth first.
func k3Steps(steps []*DerivationStep, id string) []*DerivationStep {
	var out []*DerivationStep
	for _, s := range steps {
		if s == nil {
			continue
		}
		if s.ID == id {
			out = append(out, s)
		}
		out = append(out, k3Steps(s.Children, id)...)
	}
	return out
}

func k3Step(t *testing.T, d *Derivation, id string) *DerivationStep {
	t.Helper()
	found := k3Steps(d.Steps, id)
	if len(found) == 0 {
		t.Fatalf("no step %q recorded", id)
	}
	return found[0]
}

func k3Work(t *testing.T, s *DerivationStep, equation string) string {
	t.Helper()
	for _, w := range s.Work {
		if w.Equation == equation {
			return w.Value
		}
	}
	t.Fatalf("step %s: no work line %q in %+v", s.ID, equation, s.Work)
	return ""
}

func k3Named(t *testing.T, s *DerivationStep, list []NamedValue, name string) string {
	t.Helper()
	for _, v := range list {
		if v.Name == name {
			return v.Value.Tower
		}
	}
	t.Fatalf("step %s: no value %q", s.ID, name)
	return ""
}

// k3Parse parses a recorded value; mustParseRational rejects a bare 0.
func k3Parse(t *testing.T, s string) *RationalFunc {
	t.Helper()
	if strings.TrimSpace(s) == "0" {
		return rationalZero
	}
	return mustParseRational(t, s)
}

// k3Equal compares two recorded values as rational functions.
func k3Equal(t *testing.T, label, got, want string) {
	t.Helper()
	if d := k3Parse(t, got).Sub(k3Parse(t, want)).Simplify(); !d.IsZero() {
		t.Fatalf("%s: recorded %s, want %s", label, got, want)
	}
}

// k3Proportional checks that got/want is a nonzero constant.
func k3Proportional(t *testing.T, label, got, want string) {
	t.Helper()
	q := k3Parse(t, got).Div(k3Parse(t, want)).Simplify()
	if q.IsZero() || !q.IsConstant() {
		t.Fatalf("%s: recorded %s is not a constant multiple of %s", label, got, want)
	}
}

// k3Tuple splits a recorded "(a, b, c)".
func k3Tuple(s string) []string {
	s = strings.TrimSuffix(strings.TrimPrefix(s, "("), ")")
	return strings.Split(s, ", ")
}

// Ex 2.2.1 (pp.40-41): the B column of the book's table and g, h. The book runs the original
// version (partial fractions first); the B values and g agree with the quadratic version because a
// proper g has a unique decomposition Σ B/V^j with deg B < deg V. The C and A columns belong to
// the version, so they are not compared.
func TestStepsEx221HermiteReduceK3wnj(t *testing.T) {
	d := k3Derivation(t, "(x^7-24*x^4-4*x^2+8*x-8)/(x^8+6*x^6+12*x^4+8*x^2)")
	h := k3Step(t, d, "rat.hermite")
	sq := k3Tuple(k3Work(t, h, "SquareFree(D) = (D_1, ..., D_m)"))
	if len(sq) != 3 {
		t.Fatalf("SquareFree(D) = %v, want (D_1, D_2, D_3)", sq)
	}
	for i, want := range []string{"1", "x", "x^2 + 2"} { // D = x^2 (x^2+2)^3 = D_2^2 D_3^3
		k3Equal(t, "D_"+string(rune('1'+i)), sq[i], want)
	}
	k3Equal(t, "B at i = 2, j = 1", k3Work(t, h, "i = 2, j = 1: B"), "1")
	k3Equal(t, "B at i = 3, j = 2", k3Work(t, h, "i = 3, j = 2: B"), "6*x")
	k3Equal(t, "B at i = 3, j = 1", k3Work(t, h, "i = 3, j = 1: B"), "-x + 3")
	k3Equal(t, "g", k3Named(t, h, h.Output, "g"), "1/x + 6*x/(x^2+2)^2 - (x-3)/(x^2+2)")
	k3Equal(t, "h", k3Named(t, h, h.Output, "h = A/D"), "1/x")
	p := k3Step(t, d, "rat.polydivide")
	k3Equal(t, "numerator(h)", k3Named(t, p, p.Input, "numerator(h)"), "1")
	k3Equal(t, "denominator(h)", k3Named(t, p, p.Input, "denominator(h)"), "x")
	k3Equal(t, "Q", k3Named(t, p, p.Output, "Q"), "0")
}

// A variation: one squarefree factor of multiplicity 2 with U = 1, then LogToReal with u = 0.
func TestStepsHermiteVariationK3wnj(t *testing.T) {
	d := k3Derivation(t, "1/(x^2+1)^2")
	h := k3Step(t, d, "rat.hermite")
	k3Equal(t, "U", k3Work(t, h, "i = 2: U = D/V^2"), "1")
	k3Equal(t, "B", k3Work(t, h, "i = 2, j = 1: B"), "x/2") // B*2x + C*(x^2+1) = -1, deg B < 2
	k3Equal(t, "g", k3Named(t, h, h.Output, "g"), "x/(2*x^2 + 2)")
	r := k3Step(t, d, "rat.real")
	k3Equal(t, "v", k3Work(t, r, "P(0, v) = c - a*v^2 = 0 gives v"), "1/4")
	atan := k3Step(t, d, "rat.real.atan")
	if !strings.Contains(k3Named(t, atan, atan.Output, "term 1"), "arctan(x)") {
		t.Fatalf("term %v", atan.Output)
	}
}

// Ex 2.4.1 (pp.48-49) and Ex 2.5.1 (p.52): the resultant, the subresultant of degree 3 and the gcd.
func TestStepsEx241Ex251LazardRiobooTragerK3wnj(t *testing.T) {
	d := k3Derivation(t, "(x^4-3*x^2+6)/(x^6-5*x^4+5*x^2+4)")
	lp := k3Step(t, d, "rat.logpart")
	R := k3Work(t, lp, "R(z) = resultant(D, A - z*D(D))")
	k3Equal(t, "R = R_6", R, "2930944*z^6 + 2198208*z^4 + 549552*z^2 + 45796")
	k3Equal(t, "R = 45796 Q_3^3", R, "45796*(4*z^2 + 1)^3")
	sq := k3Tuple(k3Work(t, lp, "SquareFree(r_s) = (Q_1, ..., Q_n)"))
	if len(sq) != 3 {
		t.Fatalf("SquareFree(r_s) = %v, want (1, 1, Q_3)", sq)
	}
	k3Proportional(t, "Q_3", sq[2], "4*z^2 + 1")
	S := k3Work(t, lp, "Q = 4*z^2 + 1 (multiplicity 3): S = the PRS remainder of degree 3")
	k3Equal(t, "S_3 = R_3", S, "(800*z^3 - 14*z)*x^3 - (400*z^2 - 7)*x^2 - (2440*z^3 - 32*z)*x + 792*z^2 - 16")
	k3Equal(t, "lc_x(S_3)", k3Work(t, lp, "Q = 4*z^2 + 1: gcd(lc_x(S), Q) = 1, so no Mulders correction (footnote 4, p.51); lc_x(S)"),
		"800*z^3 - 14*z")
	// Ex 2.5.1: S_3(a, x) = -214a(x^3 + 2ax^2 - 3x - 4a) modulo 4a^2 + 1, i.e. Ex 2.4.1's G_a up to a constant.
	diff := mustParseRational(t, S).Sub(mustParseRational(t, "-214*z*(x^3 + 2*z*x^2 - 3*x - 4*z)")).Simplify()
	if !diff.Den.IsConstant() {
		t.Fatalf("difference %s", diff)
	}
	_, rem, err := PolyDivide(PolyMVToPolyOverField(diff.Num, "z"), parsePolyOverField(t, "4*z^2 + 1", "z"))
	if err != nil || !rem.IsZero() {
		t.Fatalf("S_3 - (-214a)(x^3 + 2ax^2 - 3x - 4a) is not 0 modulo 4a^2 + 1: remainder %v (%v)", rem, err)
	}
}

// Ex 2.5.2 (p.53): HermiteReduce, PolyDivide, then LRT on 36/(x^5 - 2x^4 - 2x^3 + 4x^2 + x - 2).
func TestStepsEx252FullPipelineK3wnj(t *testing.T) {
	d := k3Derivation(t, "36/(x^5-2*x^4-2*x^3+4*x^2+x-2)")
	h := k3Step(t, d, "rat.hermite")
	k3Equal(t, "g", k3Named(t, h, h.Output, "g"), "(12*x + 6)/(x^2 - 1)")
	p := k3Step(t, d, "rat.polydivide")
	k3Equal(t, "h", k3Named(t, p, p.Input, "numerator(h)")+"/("+k3Named(t, p, p.Input, "denominator(h)")+")", "12/(x^2 - x - 2)")
	k3Equal(t, "Q", k3Named(t, p, p.Output, "Q"), "0")
	k3Proportional(t, "R", k3Named(t, p, p.Output, "R"), "12")
	lp := k3Step(t, d, "rat.logpart")
	k3Proportional(t, "resultant", k3Work(t, lp, "R(z) = resultant(D, A - z*D(D))"), "z^2 - 16")
	// The book keeps Q_1 = z^2 - 16 and S(a, x) = x - 1/2 - 3a/8; the code factors Q_1 over Q
	// (a recorded deviation) and takes the gcd at each rational root.
	if lp.Deviation == "" {
		t.Fatalf("the factorization of Q_1 over Q must be recorded as a deviation")
	}
	for _, alpha := range []string{"4", "-4"} {
		var S string
		for _, w := range lp.Work {
			if strings.Contains(w.Equation, "S = gcd(D, A - α*D(D)) at α = "+alpha) {
				S = w.Value
			}
		}
		if S == "" {
			t.Fatalf("no gcd recorded at α = %s: %+v", alpha, lp.Work)
		}
		k3Proportional(t, "S(α, x) at α = "+alpha, S, "x - 1/2 - 3*("+alpha+")/8")
	}
}

// Ex 2.8.1 (pp.63-64): LogToAtan(x^3 - 3x, x^2 - 2), level by level against the table on p.64.
// The code's extended Euclidean algorithm may return G scaled, so D/G and C/G are compared.
func TestStepsEx281LogToAtanK3wnj(t *testing.T) {
	rec := newStepRecorder()
	s := beginLogToAtanStep(rec, "Ex 2.8.1")
	A := mustParseRational(t, "x^3 - 3*x")
	B := mustParseRational(t, "x^2 - 2")
	terms, err := riobooArctanTermsStep(A, B, "x", NewRationalFuncFromInt(2), s)
	rec.End(s)
	if err != nil || len(terms) != 3 {
		t.Fatalf("terms %v, %v", terms, err)
	}
	k3Equal(t, "level 0 A", k3Work(t, s, "level 0: A"), "x^3 - 3*x")
	k3Equal(t, "level 0 B", k3Work(t, s, "level 0: B"), "x^2 - 2")
	G0 := k3Work(t, s, "level 0: G")
	k3Equal(t, "level 0 D/G", "("+k3Work(t, s, "level 0: D")+")/("+G0+")", "x^2/2 - 1/2")
	k3Equal(t, "level 0 C/G", "("+k3Work(t, s, "level 0: C")+")/("+G0+")", "x/2")
	k3Equal(t, "level 0 (AD+BC)/G", k3Work(t, s, "level 0: 2*arctan((A*D + B*C)/G) with (A*D + B*C)/G"), "x^5/2 - 3*x^3/2 + x/2")
	k3Proportional(t, "level 1 A", k3Work(t, s, "level 1: A"), "x^2/2 - 1/2")
	k3Proportional(t, "level 1 B", k3Work(t, s, "level 1: B"), "x/2")
	k3Equal(t, "level 1 (AD+BC)/G", k3Work(t, s, "level 1: 2*arctan((A*D + B*C)/G) with (A*D + B*C)/G"), "x^3")
	k3Equal(t, "level 2 A/B", k3Work(t, s, "level 2: B | A, so 2*arctan(A/B) with A/B"), "x")
	// (2.20): the three arctangents with coefficient 2, i.e. LogToAtan's 2*arctan(a_i).
	for i, want := range []string{"x^5/2 - 3*x^3/2 + x/2", "x^3", "x"} {
		k3Equal(t, "term argument", terms[i].Arg.String(), want)
		k3Equal(t, "term coefficient", terms[i].Coeff.String(), "2")
	}
}

// Variations of LogToAtan: B | A at once, and the swap when deg A < deg B.
func TestStepsLogToAtanVariationsK3wnj(t *testing.T) {
	rec := newStepRecorder()
	s := beginLogToAtanStep(rec, "B | A")
	if _, err := riobooArctanTermsStep(mustParseRational(t, "2*x"), mustParseRational(t, "2"), "x", rationalOne, s); err != nil {
		t.Fatal(err)
	}
	k3Equal(t, "A/B", k3Work(t, s, "level 0: B | A, so 2*arctan(A/B) with A/B"), "x")
	s = beginLogToAtanStep(rec, "swap")
	if _, err := riobooArctanTermsStep(mustParseRational(t, "1"), mustParseRational(t, "x"), "x", rationalOne, s); err != nil {
		t.Fatal(err)
	}
	k3Work(t, s, "level 0: deg A < deg B, so LogToAtan(-B, A)")
	k3Equal(t, "A/B after the swap", k3Work(t, s, "level 1: B | A, so 2*arctan(A/B) with A/B"), "-x")
}

// Ex 2.8.3 (pp.69-70): LogToReal on Ex 2.4.1's log part. The book's S is monic,
// x^3 + 2tx^2 - 3x - 4t; the code's is R_3 = -214t(x^3 + 2tx^2 - 3x - 4t) modulo 4t^2 + 1 (Ex 2.5.1),
// so at t = i/2 its A + iB is -107i times the book's: A = 107*B_book and B = -107*A_book.
func TestStepsEx283LogToRealK3wnj(t *testing.T) {
	d := k3Derivation(t, "(x^4-3*x^2+6)/(x^6-5*x^4+5*x^2+4)")
	r := k3Step(t, d, "rat.real")
	k3Equal(t, "P", k3Work(t, r, "R(u + i*v) = P + i*Q: P"), "4*u^2 - 4*v^2 + 1")
	k3Equal(t, "Q", k3Work(t, r, "R(u + i*v) = P + i*Q: Q"), "8*u*v")
	k3Equal(t, "u", k3Work(t, r, "R has no z term, so Q = 2*a*u*v = 0 with v > 0 gives u"), "0")
	k3Equal(t, "v", k3Work(t, r, "P(0, v) = c - a*v^2 = 0 gives v"), "1/2")
	k3Equal(t, "A", k3Work(t, r, "S(u + i*v, x) = A + i*B: A"), "107*(x^2 - 2)")
	k3Equal(t, "B", k3Work(t, r, "S(u + i*v, x) = A + i*B: B"), "-107*(x^3 - 3*x)")
	if got := k3Work(t, r, "D(real form) = D(complex form), checked exactly"); got != "holds" {
		t.Fatalf("conversion check %q", got)
	}
	atan := k3Step(t, d, "rat.real.atan")
	// b = 1/2 times 2*arctan(...): coefficient 1 on each of the arctangents of (2.20).
	for i, want := range []string{"(x^5 - 3*x^3 + x)/2", "x^3", "x"} {
		term := k3Named(t, atan, atan.Output, "term "+string(rune('1'+i)))
		coeff, arg, ok := strings.Cut(term, ")*arctan(")
		if !ok {
			t.Fatalf("term %q", term)
		}
		k3Equal(t, "coefficient", strings.TrimPrefix(coeff, "("), "1")
		k3Equal(t, "argument", strings.TrimSuffix(arg, ")"), want)
	}
}

// Spec §2.5 (docs/teaching_trace_report.md): 1/(x^3 - 1). The code factors R = 1 - 27t^3 over Q
// (recorded as a deviation), so LogToReal sees the factor 9t^2 + 3t + 1 rather than R itself; the
// solutions, A, B and the result are §2.5's.
func TestStepsSection25RationalCaseK3wnj(t *testing.T) {
	d := k3Derivation(t, "1/(x^3-1)")
	h := k3Step(t, d, "rat.hermite")
	k3Equal(t, "Squarefree(D)", k3Work(t, h, "SquareFree(D) = (D_1, ..., D_m)"), "(x^3 - 1)")
	k3Equal(t, "g", k3Named(t, h, h.Output, "g"), "0")
	p := k3Step(t, d, "rat.polydivide")
	k3Equal(t, "Q", k3Named(t, p, p.Output, "Q"), "0")
	lp := k3Step(t, d, "rat.logpart")
	k3Equal(t, "R(t)", k3Work(t, lp, "R(z) = resultant(D, A - z*D(D))"), "1 - 27*z^3")
	k3Equal(t, "the factors of Q_1 over Q",
		"("+strings.ReplaceAll(k3Work(t, lp, "Q_1 factored over Q"), ", ", ")*(")+")", "(3*z - 1)*(9*z^2 + 3*z + 1)")
	k3Equal(t, "S at the root 1/3", k3Work(t, lp, "Q = 3*z - 1 (multiplicity 1): S = gcd(D, A - α*D(D)) at α = 1/3"), "x - 1")
	k3Equal(t, "S_1", k3Work(t, lp, "Q = 9*z^2 + 3*z + 1 (multiplicity 1): S = the PRS remainder of degree 1"), "3*z*(x - 3*z)")
	k3Equal(t, "lc_x(S_1)", k3Work(t, lp, "Q = 9*z^2 + 3*z + 1: gcd(lc_x(S), Q) = 1, so no Mulders correction (footnote 4, p.51); lc_x(S)"), "3*z")
	if !strings.Contains(k3Named(t, lp, lp.Output, "log part 2"), "log(x - 3*z)") {
		t.Fatalf("monic S(a, x) = x - 3a: %v", lp.Output)
	}
	r := k3Step(t, d, "rat.real")
	k3Equal(t, "u", k3Work(t, r, "Q = v*(2*a*u + b) = 0 with v > 0 gives u = -b/(2*a)"), "-1/6")
	k3Equal(t, "v^2", k3Work(t, r, "P(u, v) = 0 then gives v^2 = (4*a*c - b^2)/(4*a^2)"), "1/12") // v = sqrt(3)/6
	k3Equal(t, "A", k3Work(t, r, "S(u + i*v, x) = A + i*B: A = S1*u + S0"), "x + 1/2")
	k3Equal(t, "B/v", k3Work(t, r, "S(z, x) modulo R(z) = S1*z + S0: S1"), "-3") // B = -3v = -sqrt(3)/2
	k3Equal(t, "u*log(A^2 + B^2)", strings.TrimSuffix(strings.TrimPrefix(k3Work(t, r, "u*log(A^2 + B^2)"), "(-1/6)*log("), ")"),
		"x^2 + x + 1")
	atan := k3Step(t, d, "rat.real.atan")
	k3Work(t, atan, "level 0: B | A, so 2*arctan(A/B) with A/B")
	// The term splits as (c0 + c1*v)*arctan(a0 + a1*v): c = -2v, a = (4x + 2)v, i.e. at v = sqrt(3)/6
	// -(1/sqrt(3))*arctan((2x + 1)/sqrt(3)).
	term := k3Named(t, atan, atan.Output, "term 1 with v^2 = 1/12")
	if term != "(0 + (-2)*v)*arctan(0 + (4*x + 2)*v)" {
		t.Fatalf("term %q", term)
	}
	if got := k3Named(t, r, r.Output, "real form"); got != "(-1/6)*log(x^2 + x + 1) + (-1)/sqrt(3)*arctan((2*x + 1)/sqrt(3))" {
		t.Fatalf("real form %q", got)
	}
}

// A variation of LogToReal with u ≠ 0 and v rational: x/(x^2 + 2x + 5), poles -1 ± 2i with residues
// 1/2 ± i/4, so ∫ = (1/2)*log(x^2 + 2x + 5) - (1/2)*arctan((x + 1)/2).
func TestStepsLogToRealVariationK3wnj(t *testing.T) {
	d := k3Derivation(t, "x/(x^2+2*x+5)")
	r := k3Step(t, d, "rat.real")
	k3Equal(t, "u", k3Work(t, r, "Q = v*(2*a*u + b) = 0 with v > 0 gives u = -b/(2*a)"), "1/2")
	k3Equal(t, "v^2", k3Work(t, r, "P(u, v) = 0 then gives v^2 = (4*a*c - b^2)/(4*a^2)"), "1/16")
	atan := k3Step(t, d, "rat.real.atan")
	if len(atan.Output) == 0 {
		t.Fatalf("no LogToAtan terms")
	}
	// Real roots: no LogToReal step.
	d = k3Derivation(t, "1/(x^2-2)")
	if found := k3Steps(d.Steps, "rat.real"); len(found) != 0 {
		t.Fatalf("1/(x^2-2) has real residues but recorded LogToReal: %+v", found)
	}
}

// The faithful path needs the recorder: the shipped run attaches no derivation.
func TestFaithfulRationalPathNeedsTheRecorderK3wnj(t *testing.T) {
	for _, expr := range []string{"1/(x^3-1)", "36/(x^5-2*x^4-2*x^3+4*x^2+x-2)"} {
		plain, err := integrateExprExactCore(expr, "x", &IntegrateOptions{AllowSplit: true, AllowHeuristics: true, Verify: true}, nil)
		if err != nil {
			t.Fatal(err)
		}
		if plain.Derivation != nil {
			t.Fatalf("%s: the shipped run recorded a derivation", expr)
		}
	}
}
