package polynomial

import (
	"errors"
	"fmt"
	"strings"
	"testing"
)

// Tests of the Risch differential equation records and certificates of steps mode (Bronstein Ch.6,
// box p.181; IntegrateHyperexponentialPolynomial, box p.162; Ferratica-2tlmv "steps-2c").
// They read RECORDED values (steps and certificates), never rendered text. The book examples are
// read off the rendered pages: Ex 6.1.1 p.186, Ex 6.1.2 p.186, Ex 6.3.2 p.199, Ex 6.4.1 pp.203-204,
// Ex 6.5.1 p.208, Ex 5.9.1 p.162.

// rdeRecorded builds the tower and installs a step recorder on its field.
func rdeRecorded(t *testing.T, tower string) (*FieldBuilder, *DifferentialField) {
	t.Helper()
	fb := rjcsr3Field(t, tower)
	fb.Field.steps = newStepRecorder()
	return fb, fb.Field
}

// rdeSolve runs RischDEGeneral on the top generator of field.
func rdeSolve(t *testing.T, fb *FieldBuilder, f, g string) *RischDEResultRational {
	t.Helper()
	field := fb.Field
	res, err := RischDEGeneral(rjcsr3RF(t, fb, f), rjcsr3RF(t, fb, g), field.DerivOp, field, field.GetTopVariable())
	if err != nil {
		t.Fatalf("Dy + (%s)y = %s: %v", f, g, err)
	}
	return res
}

// rdeRecordedStep returns the first recorded step with the given ID.
func rdeRecordedStep(t *testing.T, field *DifferentialField, id string) *DerivationStep {
	t.Helper()
	found := k3Steps(field.steps.Steps(), id)
	if len(found) == 0 {
		t.Fatalf("no step %q recorded", id)
	}
	return found[0]
}

// rdeWorkLine returns the value of the work line whose equation starts with prefix.
func rdeWorkLine(t *testing.T, s *DerivationStep, prefix string) string {
	t.Helper()
	for _, w := range s.Work {
		if strings.HasPrefix(w.Equation, prefix) {
			return w.Value
		}
	}
	t.Fatalf("step %s: no work line starting %q in %+v", s.ID, prefix, s.Work)
	return ""
}

// rdeRows returns the NoCancel1 table rows of a step as maps m, p, q, n, c -> value.
func rdeRows(t *testing.T, s *DerivationStep) []map[string]string {
	t.Helper()
	var rows []map[string]string
	for _, w := range s.Work {
		if w.Equation != "m, p, q, n, c" {
			continue
		}
		row := map[string]string{}
		for _, part := range strings.Split(w.Value, "; ") {
			kv := strings.SplitN(part, " = ", 2)
			if len(kv) != 2 {
				t.Fatalf("malformed row %q", w.Value)
			}
			row[kv[0]] = kv[1]
		}
		rows = append(rows, row)
	}
	return rows
}

// rdeSame fails unless the recorded value equals want as an element of the tower.
func rdeSame(t *testing.T, fb *FieldBuilder, label, got, want string) {
	t.Helper()
	if d := rjcsr3RF(t, fb, got).Sub(rjcsr3RF(t, fb, want)).Simplify(); !d.IsZero() {
		t.Fatalf("%s: recorded %s, want %s", label, got, want)
	}
}

// rdeFirstPower returns the first recorded step of a power t^i (any i), depth first.
func rdeFirstPower(steps []*DerivationStep) *DerivationStep {
	for _, s := range steps {
		if s == nil {
			continue
		}
		if strings.HasPrefix(s.ID, "exp.poly.i") {
			return s
		}
		if found := rdeFirstPower(s.Children); found != nil {
			return found
		}
	}
	return nil
}

// rdeChain flattens a certificate and its Inner chain.
func rdeChain(c *NoSolutionCertificate) []*NoSolutionCertificate {
	var out []*NoSolutionCertificate
	for ; c != nil; c = c.Inner {
		out = append(out, c)
	}
	return out
}

func rdeChainHas(c *NoSolutionCertificate, stepPart string) *NoSolutionCertificate {
	for _, link := range rdeChain(c) {
		if strings.Contains(link.Step, stepPart) {
			return link
		}
	}
	return nil
}

// Ex 6.1.1 (p.186): Dy + y = 1/x over Q(x), D = d/dx, has e_n = x not dividing d_n h^2 = 1, so no
// solution (the integral of e^x/x is not elementary).
func TestRDEEx611NormalDenominatorCertificate2c(t *testing.T) {
	fb, field := rdeRecorded(t, "base")
	res := rdeSolve(t, fb, "1", "1/x")
	if res.HasSolution {
		t.Fatalf("Dy + y = 1/x has no solution in Q(x); got y = %v", res.Y)
	}
	c := res.Certificate
	if c == nil || !strings.Contains(c.Step, "RdeNormalDenominator") || !strings.Contains(c.Theorem, "6.1.1(ii)") ||
		!strings.Contains(c.Statement, "e_n = x") {
		t.Fatalf("certificate %+v", c)
	}
	normal := rdeRecordedStep(t, field, "rde.normal")
	k3Equal(t, "h", rdeWorkLine(t, normal, "h = "), "1")
	k3Equal(t, "e_n", rdeWorkLine(t, normal, "e_n"), "x")
	if got := k3Work(t, normal, "no solution"); got != c.String() {
		t.Fatalf("the normal-denominator step records the failure %q, want the certificate %q", got, c.String())
	}
	root := rdeRecordedStep(t, field, "rde")
	if got := k3Work(t, root, "no solution"); got != c.String() {
		t.Fatalf("the root step records the failure %q, want the certificate %q", got, c.String())
	}
	if len(k3Steps(field.steps.Steps(), "rde.bound")) != 0 {
		t.Fatalf("steps after the proof must not run")
	}
}

// Variations of Ex 6.1.1: e_n = x^k (k = 1, 2, 3) never divides d_n h^2 for f = 1; for f with a
// positive-integer residue the weak normalizer moves the pole and the equation is solvable.
func TestRDENormalDenominatorVariations2c(t *testing.T) {
	for _, tc := range []struct{ g, step string }{
		{"1/x", "RdeNormalDenominator"},
		{"1/(x+1)", "RdeNormalDenominator"},
		{"1/(x*(x+1))", "RdeNormalDenominator"},
		// e_n = x^k divides d_n h^2 for k >= 2 (h = x^(k-1)), so the equation reaches the
		// coefficient comparison, which has no solution of degree <= 0.
		{"1/x^2", "coefficient comparison"},
		{"1/x^3", "coefficient comparison"},
	} {
		fb := rjcsr3Field(t, "base")
		res := rdeSolve(t, fb, "1", tc.g)
		if res.HasSolution || res.Certificate == nil || !strings.Contains(res.Certificate.Step, tc.step) {
			t.Fatalf("Dy + y = %s: HasSolution %v, certificate %v", tc.g, res.HasSolution, res.Certificate)
		}
	}
	// A positive-integer residue is normalized away (WeakNormalizer, p.183): the equation is solvable
	// (rjcsr3 "residue1"), and a solved equation carries no certificate.
	fb := rjcsr3Field(t, "base")
	solved := rdeSolve(t, fb, "1/x+1", "1/x")
	if !solved.HasSolution || solved.Certificate != nil {
		t.Fatalf("HasSolution %v, certificate %v", solved.HasSolution, solved.Certificate)
	}
}

// Ex 6.3.2 (p.199): Dy - 2xy = 1 over Q(x) gives the degree bound n = 0, so y is a constant, but
// -2xy = 1 has no constant solution: no solution (the integral of exp(-x^2) is not elementary).
func TestRDEEx632BoundAndNoCancel1Certificate2c(t *testing.T) {
	fb, field := rdeRecorded(t, "base")
	res := rdeSolve(t, fb, "-2*x", "1")
	if res.HasSolution {
		t.Fatalf("Dy - 2xy = 1 has no solution; got y = %v", res.Y)
	}
	bound := rdeRecordedStep(t, field, "rde.bound")
	if bound.Algorithm.Name != "RdeBoundDegreeBase" || !strings.Contains(bound.Algorithm.Box, "p.199") {
		t.Fatalf("bound step %+v", bound.Algorithm)
	}
	k3Equal(t, "n", k3Named(t, bound, bound.Output, "n"), "0")
	c := res.Certificate
	if c == nil || !strings.Contains(c.Step, "PolyRischDENoCancel1") || !strings.Contains(c.Theorem, "6.5.1") ||
		!strings.Contains(c.Statement, "m = -1 < 0") {
		t.Fatalf("certificate %+v", c)
	}
	poly := rdeRecordedStep(t, field, "rde.poly")
	if got := k3Work(t, poly, "no solution"); poly.Algorithm.Name != "PolyRischDENoCancel1" || got != c.String() {
		t.Fatalf("poly step %+v failure %q", poly.Algorithm, got)
	}
}

// Variations of Ex 6.3.2: Dy - k*x^j*y = 1 has the bound n = 0, and NoCancel1 fails with m = -j < 0.
func TestRDENoCancel1FailureVariations2c(t *testing.T) {
	for j := 1; j <= 3; j++ {
		fb, _ := rdeRecorded(t, "base")
		res := rdeSolve(t, fb, fmt.Sprintf("-%d*x^%d", j+1, j), "1")
		if res.HasSolution || res.Certificate == nil ||
			!strings.Contains(res.Certificate.Statement, fmt.Sprintf("m = -%d < 0", j)) {
			t.Fatalf("j = %d: HasSolution %v, certificate %v", j, res.HasSolution, res.Certificate)
		}
	}
}

// Ex 6.5.1 (p.208): over k = Q(x)(t), Dt = t^2 + 1, Dy + (t^2+1)y = t^3 + (x+1)t^2 + t + x + 2 has
// y = t + x. The NoCancel1 table has the rows (m, p, q, n, c) = (1, t, t, 0, x t^2 + x + 1) and
// (0, x, t + x, -1, 0).
func TestRDEEx651NoCancel1TableRows2c(t *testing.T) {
	fb, field := rdeRecorded(t, "tan")
	res := rdeSolve(t, fb, "t^2+1", "t^3+(x+1)*t^2+t+x+2")
	if !res.HasSolution || res.Certificate != nil {
		t.Fatalf("HasSolution %v, certificate %v", res.HasSolution, res.Certificate)
	}
	if d := res.Y.Sub(rjcsr3RF(t, fb, "t+x")).Simplify(); !d.IsZero() {
		t.Fatalf("y = %v, want t + x", res.Y)
	}
	poly := rdeRecordedStep(t, field, "rde.poly")
	if poly.Algorithm.Name != "PolyRischDENoCancel1" || !strings.Contains(poly.Algorithm.Box, "p.208") {
		t.Fatalf("poly step %+v", poly.Algorithm)
	}
	rows := rdeRows(t, poly)
	if len(rows) != 2 {
		t.Fatalf("expected the two rows of the book's table, got %v", rows)
	}
	want := []struct{ m, p, q, n, c string }{
		{"1", "t", "t", "0", "x*t^2+x+1"},
		{"0", "x", "t+x", "-1", "0"},
	}
	for i, w := range want {
		if rows[i]["m"] != w.m || rows[i]["n"] != w.n {
			t.Fatalf("row %d: %v, want m = %s, n = %s", i+1, rows[i], w.m, w.n)
		}
		rdeSame(t, fb, fmt.Sprintf("row %d p", i+1), rows[i]["p"], w.p)
		rdeSame(t, fb, fmt.Sprintf("row %d q", i+1), rows[i]["q"], w.q)
		rdeSame(t, fb, fmt.Sprintf("row %d c", i+1), rows[i]["c"], w.c)
	}
	bound := rdeRecordedStep(t, field, "rde.bound")
	if bound.Algorithm.Name != "RdeBoundDegreeNonLinear" {
		t.Fatalf("bound step %+v", bound.Algorithm)
	}
	k3Equal(t, "n", k3Named(t, bound, bound.Output, "n"), "1")
}

// Ex 6.1.2 -> 6.4.1 (pp.186, 192, 202-204): Dy + (t^2+1)y = 1/t^2 over Q(x)(t), t = tan x. The
// normal denominator has h = t, and the recursive SPDE call has n = -1 with c != 0: no solution.
func TestRDEEx612Ex641SPDECertificateChain2c(t *testing.T) {
	fb, field := rdeRecorded(t, "tan")
	res := rdeSolve(t, fb, "t^2+1", "1/t^2")
	if res.HasSolution {
		t.Fatalf("expected no solution, got y = %v", res.Y)
	}
	normal := rdeRecordedStep(t, field, "rde.normal")
	rdeSame(t, fb, "h", rdeWorkLine(t, normal, "h = "), "t")
	chain := rdeChain(res.Certificate)
	last := chain[len(chain)-1]
	if !strings.Contains(last.Step, "SPDE") || !strings.Contains(last.Statement, "n = -1 < 0") ||
		!strings.Contains(last.Theorem, "6.4.1") {
		t.Fatalf("certificate chain %v", res.Certificate)
	}
	spde := rdeRecordedStep(t, field, "rde.spde")
	if got := k3Work(t, spde, "no solution"); got != last.String() || len(spde.Output) != 0 {
		t.Fatalf("spde step failure %q, outputs %v", got, spde.Output)
	}
	if len(k3Steps(field.steps.Steps(), "rde.poly")) != 0 {
		t.Fatalf("the polynomial step must not run after the SPDE proof")
	}
}

// Variations of Ex 6.4.1: the special poles at t^2 + 1 that cancel give solutions, the normal pole
// at t of order k >= 1 with f = t^2 + 1 does not (k = 2, 3).
func TestRDEHypertangentNormalPoleVariations2c(t *testing.T) {
	for _, g := range []string{"1/t^2", "1/t^3", "1/(x*t^2)"} {
		fb, _ := rdeRecorded(t, "tan")
		res := rdeSolve(t, fb, "t^2+1", g)
		if res.HasSolution || res.Certificate == nil {
			t.Fatalf("g = %s: HasSolution %v certificate %v", g, res.HasSolution, res.Certificate)
		}
	}
}

// IntegrateSteps: the integral of e^x/x. The step of the power t^1 records the proof and the
// certificate chain is IntegrateHyperexponentialPolynomial (Thm 5.9.1) -> RdeNormalDenominator.
func TestStepsExpOverXCertificateChain2c(t *testing.T) {
	rep, err := IntegrateSteps("exp(x)/x", "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatal(err)
	}
	d := rep.Derivation
	if d == nil || d.Verdict != DerivationProvedNotElementary || d.Certificate == nil {
		t.Fatalf("derivation %+v", d)
	}
	c := d.Certificate
	if !strings.Contains(c.Step, "IntegrateHyperexponentialPolynomial") || !strings.Contains(c.Theorem, "5.9.1") ||
		c.Inner == nil || !strings.Contains(c.Inner.Step, "RdeNormalDenominator") {
		t.Fatalf("certificate %v", c)
	}
	power := k3Step(t, d, "exp.poly.i1")
	k3Equal(t, "a_i", k3Named(t, power, power.Input, "a_i"), "1/x")
	if got := k3Work(t, power, "no solution"); len(power.Output) != 0 || got != c.String() {
		t.Fatalf("power step outputs %v failure %q", power.Output, got)
	}
	// The RDE of the box nests under the power's step.
	if len(k3Steps(power.Children, "rde")) != 1 {
		t.Fatalf("the Risch DE must be recorded under the power step: %+v", power.Children)
	}
}

// The integral of x e^x: the power t^1 has a_1 = x and v_1 = x - 1; the NoCancel1 table of
// Dv + v = x with n = 1 (RdeBoundDegreeBase) has the rows (m, p, q, n, c) = (1, x, x, 0, -1) and
// (0, -1, x - 1, -1, 0).
func TestStepsXExpXRecordsThePower2c(t *testing.T) {
	rep, err := IntegrateSteps("x*exp(x)", "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatal(err)
	}
	d := rep.Derivation
	if d == nil || d.Verdict != DerivationElementary {
		t.Fatalf("derivation %+v", d)
	}
	power := k3Step(t, d, "exp.poly.i1")
	k3Equal(t, "a_i", k3Named(t, power, power.Input, "a_i"), "x")
	k3Equal(t, "v_i", k3Named(t, power, power.Output, "v_i"), "x - 1")
	bound := k3Steps(power.Children, "rde.bound")
	if len(bound) != 1 {
		t.Fatalf("expected one degree-bound step below the power, got %d", len(bound))
	}
	k3Equal(t, "n", k3Named(t, bound[0], bound[0].Output, "n"), "1")
	polys := k3Steps(power.Children, "rde.poly")
	if len(polys) != 1 || polys[0].Algorithm.Name != "PolyRischDENoCancel1" {
		t.Fatalf("poly steps %+v", polys)
	}
	rows := rdeRows(t, polys[0])
	if len(rows) != 2 {
		t.Fatalf("rows %v", rows)
	}
	for i, w := range []struct{ m, p, c string }{{"1", "x", "-1"}, {"0", "-1", "0"}} {
		if rows[i]["m"] != w.m {
			t.Fatalf("row %d: %v", i+1, rows[i])
		}
		k3Equal(t, fmt.Sprintf("row %d p", i+1), rows[i]["p"], w.p)
		k3Equal(t, fmt.Sprintf("row %d c", i+1), rows[i]["c"], w.c)
	}
	k3Equal(t, "row 2 q", rows[1]["q"], "x - 1")
}

// The integral of exp(-x^2) (Ex 6.3.2 analogue): the RDE Dv - 2x v = 1 fails in NoCancel1.
func TestStepsExpMinusXSquaredCertificate2c(t *testing.T) {
	rep, err := IntegrateSteps("exp(-x^2)", "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatal(err)
	}
	d := rep.Derivation
	if d == nil || d.Verdict != DerivationProvedNotElementary {
		t.Fatalf("derivation %+v", d)
	}
	link := rdeChainHas(d.Certificate, "PolyRischDENoCancel1")
	if link == nil || !strings.Contains(link.Theorem, "6.5.1") || !strings.Contains(link.Statement, "m = -1 < 0") {
		t.Fatalf("certificate %v", d.Certificate)
	}
	bound := k3Step(t, d, "rde.bound")
	k3Equal(t, "n", k3Named(t, bound, bound.Output, "n"), "0")
}

// Variations: the antiderivative of x^j e^(c x) is v e^(c x) with D v + c v = x^j, and the
// integrals of e^(c x)/x^j (j >= 1), e^(-x)/x and e^(x^2) are not elementary.
func TestStepsHyperexponentialVariations2c(t *testing.T) {
	for _, tc := range []struct{ expr, a, v string }{
		{"x^2*exp(x)", "x^2", "x^2 - 2*x + 2"},
		{"x^3*exp(x)", "x^3", "x^3 - 3*x^2 + 6*x - 6"},
		{"x*exp(2*x)", "x", "x/2 - 1/4"},
		// a Laurent-path integrand: one recorded power with D v - 2 v = x, v = -x/2 - 1/4
		{"x*exp(-2*x)", "x", "-x/2 - 1/4"},
	} {
		rep, err := IntegrateSteps(tc.expr, "x", AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		d := rep.Derivation
		if d == nil || d.Verdict != DerivationElementary {
			t.Fatalf("%s: derivation %+v", tc.expr, d)
		}
		power := rdeFirstPower(d.Steps)
		if power == nil {
			t.Fatalf("%s: no power step recorded", tc.expr)
		}
		k3Equal(t, tc.expr+" a_i", k3Named(t, power, power.Input, "a_i"), tc.a)
		k3Equal(t, tc.expr+" v_i", k3Named(t, power, power.Output, "v_i"), tc.v)
	}
	for _, tc := range []struct{ expr, power string }{
		{"exp(x)/x^2", "exp.poly.i1"},
		{"exp(x)/x^3", "exp.poly.i1"},
		{"exp(2*x)/x", ""},
		{"exp(-x)/x", "exp.poly.i1"},
		// the Laurent fast path (denominator c*t^m): one recorded power t^-1 and t^-2
		{"1/(x*exp(x))", "exp.poly.i-1"},
		{"(1+exp(x))/(x*exp(2*x))", "exp.poly.i-2"},
		{"exp(x^2)", "exp.poly.i1"},
	} {
		rep, err := IntegrateSteps(tc.expr, "x", AlgebraicLogDisplayExplicit)
		if err != nil {
			t.Fatalf("%s: %v", tc.expr, err)
		}
		d := rep.Derivation
		if d == nil || d.Verdict != DerivationProvedNotElementary || d.Certificate == nil {
			t.Fatalf("%s: derivation %+v", tc.expr, d)
		}
		if !strings.Contains(d.Certificate.Step, "IntegrateHyperexponentialPolynomial") ||
			!strings.Contains(d.Certificate.Theorem, "5.9.1") || d.Certificate.Inner == nil {
			t.Fatalf("%s: certificate %v", tc.expr, d.Certificate)
		}
		power := rdeFirstPower(d.Steps)
		if power == nil || (tc.power != "" && power.ID != tc.power) {
			t.Fatalf("%s: first power step %v, want %q", tc.expr, power, tc.power)
		}
		if got := k3Work(t, power, "no solution"); got != d.Certificate.String() {
			t.Fatalf("%s: power step failure %q, want %q", tc.expr, got, d.Certificate.String())
		}
	}
}

// The coefficient equation of a power is a Risch DE over the tower below: e^(e^x) has the rate
// Dt/t = e^x, which is not a constant, so the equation Dv + e^x v = 1 over Q(x)(e^x) is decided by
// the driver over a hyperexponential monomial.
func TestStepsExpOfExpCertificate2c(t *testing.T) {
	rep, err := IntegrateSteps("exp(exp(x))", "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatal(err)
	}
	d := rep.Derivation
	if d == nil || d.Verdict != DerivationProvedNotElementary || d.Certificate == nil {
		t.Fatalf("derivation %+v", d)
	}
	if !strings.Contains(d.Certificate.Step, "IntegrateHyperexponentialPolynomial") || d.Certificate.Inner == nil {
		t.Fatalf("certificate %v", d.Certificate)
	}
	root := k3Step(t, d, "rde")
	if !strings.Contains(root.Work[0].Value, "hyperexponential") {
		t.Fatalf("the Risch DE must be posed over the hyperexponential monomial: %+v", root.Work)
	}
}

// Recording changes no result: the same equations with and without a recorder agree on solvability
// and on the solution (the recorder only adds the faithful base-case boxes, which solve the same
// equations). Every decided negative carries a certificate; every positive carries none.
func TestRDERecordingChangesNoResult2c(t *testing.T) {
	for _, eq := range []rjcsr3Equation{
		{"base-solved", "base", "1", "x^2", ""},
		{"base-neg", "base", "-2*x", "1", ""},
		{"base-pole", "base", "1", "1/x^2", ""},
		{"base-residue", "base", "2/x+x", "1/x", ""},
		{"base-b0", "base", "0", "x", ""},
		{"exp-special", "exp", "1+x*t", "x", ""},
		{"exp-normal", "exp", "1+x*t", "(x*t+x-1)/(t+1)^2", ""},
		{"exp-neg", "exp", "1", "1/x", ""},
		{"log-solved", "log", "-1/x", "1", ""},
		{"log-neg", "log", "0", "1/x", ""},
		{"tan-solved", "tan", "t^2+1", "t^3+(x+1)*t^2+t+x+2", ""},
		{"tan-neg", "tan", "t^2+1", "1/t^2", ""},
		{"tan-special", "tan", "2*t", "1", ""},
	} {
		plainFB := rjcsr3Field(t, eq.tower)
		recFB, _ := rdeRecorded(t, eq.tower)
		plain := rdeSolve(t, plainFB, eq.f, eq.g)
		rec := rdeSolve(t, recFB, eq.f, eq.g)
		if plain.HasSolution != rec.HasSolution {
			t.Fatalf("%s: HasSolution %v without a recorder, %v with one", eq.name, plain.HasSolution, rec.HasSolution)
		}
		if plain.HasSolution {
			if plain.Certificate != nil || rec.Certificate != nil {
				t.Fatalf("%s: a solved equation carries a certificate", eq.name)
			}
			if d := plain.Y.Sub(rec.Y).Simplify(); !d.IsZero() {
				t.Fatalf("%s: y = %v without a recorder, %v with one", eq.name, plain.Y, rec.Y)
			}
			continue
		}
		for label, c := range map[string]*NoSolutionCertificate{"plain": plain.Certificate, "recorded": rec.Certificate} {
			if c == nil || c.Step == "" || c.Statement == "" || strings.HasPrefix(c.Theorem, "page not in the map: the deciding site") {
				t.Fatalf("%s (%s): decided negative without a named test: %+v", eq.name, label, c)
			}
		}
	}
}

// A decided "no solution" error keeps errors.Is working and carries the certificate.
func TestRDENoSolutionErrorCarriesCertificate2c(t *testing.T) {
	cert := newNoSolution("RdeNormalDenominator (Bronstein p.185)", "Corollary 6.1.1(ii), p.185", "e_n = x does not divide 1")
	err := fmt.Errorf("outer: %w; and: %w", &rdeNoSolutionError{Cert: cert}, errors.New("detection failed"))
	if !errors.Is(err, errRischDEDecidedNoSolution) {
		t.Fatalf("errors.Is must see the sentinel through %v", err)
	}
	if certificateOf(err) != cert {
		t.Fatalf("certificateOf = %v", certificateOf(err))
	}
	if certificateOf(errors.New("other")) != nil || errors.Is(errors.New("other"), errRischDEDecidedNoSolution) {
		t.Fatalf("an unrelated error carries neither")
	}
	if got := (&rdeNoSolutionError{}).Error(); got != errRischDEDecidedNoSolution.Error() {
		t.Fatalf("the message must stay %q, got %q", errRischDEDecidedNoSolution.Error(), got)
	}
}

// rischDEWithObstruction hands the driver's certificate to its caller, in the result or in the error.
func TestRDEWithObstructionCarriesCertificate2c(t *testing.T) {
	fb := rjcsr3Field(t, "base")
	field := fb.Field
	res, err := rischDEWithObstruction(rationalOne, rjcsr3RF(t, fb, "1/x^2"), field.DerivOp, field, "x", false, nil)
	cert := certificateOf(err)
	if err == nil {
		if res == nil || !res.NoSolutionDecided {
			t.Fatalf("expected a decided no-solution, got %+v", res)
		}
		cert = res.Certificate
	} else if !errors.Is(err, errRischDEDecidedNoSolution) {
		t.Fatalf("unexpected error %v", err)
	}
	if cert == nil || !strings.Contains(cert.Step, "RdeNormalDenominator") && !strings.Contains(cert.Step, "coefficient comparison") {
		t.Fatalf("certificate %v", cert)
	}
}

// The record helpers allocate nothing without a recorder.
func TestRDERecordPointsAllocateNothingWithoutARecorder2c(t *testing.T) {
	var field *DifferentialField
	f, g := rationalOne, rationalZero
	var poly *PolyOverField
	allocs := testing.AllocsPerRun(1000, func() {
		rec := field.recorder()
		rdeEndWeak(rdeBeginWeak(rec, f), poly, f, g)
		rdeEndNormal(rdeBeginNormal(rec, f, g), nil, nil, true)
		rdeEndSPDE(rdeBeginSPDE(rec, poly, poly, poly, 3), nil, nil)
		rdeNoteDegrees(nil, 1, 2, 3)
		rdeNoteBoundFormula(nil, 1, 2, 3)
		rdeNoteBoundBaseFormula(nil, 3)
		rdeNoteCancellation(nil, "test", rdeSolved, 1, nil)
		rdeNoteCoefficient(nil, "t", 1, f, g, f)
		rdeExpPowerSolved(rdeBeginExpPower(rec, 1, f, g), f)
		recordNoCancel1Row(noCancel1RowSink(field), 1, poly, poly, 1, poly)
		rdeEndRoot(nil, f, rdeSolved, "", nil)
	})
	if allocs != 0 {
		t.Fatalf("record points allocated %v times per run without a recorder", allocs)
	}
}

// The cancellation cases (Sect. 6.6): every coefficient equation of PolyRischDECancelExp is recorded
// with its solution, in k and nested; a coefficient equation with no solution in k is the
// certificate, with the proof for that sub-problem inside it.
func TestRDECancelExpRecordsEachCoefficient2c(t *testing.T) {
	fb, field := rdeRecorded(t, "exp")
	res := rdeSolve(t, fb, "1", "t")
	if !res.HasSolution {
		t.Fatal("Dy + y = t over Q(x)(exp x) has the solution t/2")
	}
	if d := res.Y.Sub(rjcsr3RF(t, fb, "t/2")).Simplify(); !d.IsZero() {
		t.Fatalf("y = %v, want t/2", res.Y)
	}
	poly := rdeRecordedStep(t, field, "rde.poly")
	if poly.Algorithm.Name != "PolyRischDECancelExp" || !strings.Contains(poly.Algorithm.Box, "p.213") {
		t.Fatalf("poly step %+v", poly.Algorithm)
	}
	var found bool
	for _, w := range poly.Work {
		if strings.HasPrefix(w.Equation, "coefficient of t^") {
			found = true
			if !strings.Contains(w.Equation, "Dy + (") || !strings.HasPrefix(w.Value, "y = ") {
				t.Fatalf("work line %+v", w)
			}
		}
	}
	if !found || len(k3Steps(poly.Children, "rde")) == 0 {
		t.Fatalf("each coefficient equation must be recorded and solved by a nested Risch DE: %+v", poly)
	}
}

func TestRDECancelExpCertificateNamesTheCoefficient2c(t *testing.T) {
	for _, tc := range []struct{ f, g string }{{"x", "t^2"}, {"x", "t"}, {"x^2", "t^3"}} {
		fb, field := rdeRecorded(t, "exp")
		res := rdeSolve(t, fb, tc.f, tc.g)
		if res.HasSolution {
			t.Fatalf("Dy + (%s)y = %s: expected no solution, got %v", tc.f, tc.g, res.Y)
		}
		link := rdeChainHas(res.Certificate, "PolyRischDECancelExp")
		if link == nil || link.Theorem != "(6.24), p.213" || !strings.Contains(link.Statement, "coefficient of t^") ||
			link.Inner == nil {
			t.Fatalf("Dy + (%s)y = %s: certificate %v", tc.f, tc.g, res.Certificate)
		}
		if k3Work(t, rdeRecordedStep(t, field, "rde.poly"), "no solution") != res.Certificate.String() {
			t.Fatalf("the polynomial step must record the certificate")
		}
	}
}

// PolyRischDECancelPrim (6.23) and in-field integration (p.211, b = 0) over a logarithm.
func TestRDEPrimitiveCancellationCertificates2c(t *testing.T) {
	fb, _ := rdeRecorded(t, "log")
	res := rdeSolve(t, fb, "1", "t")
	link := rdeChainHas(res.Certificate, "PolyRischDECancelPrim")
	if res.HasSolution || link == nil || link.Theorem != "(6.23), p.212" || link.Inner == nil {
		t.Fatalf("Dy + y = t over Q(x)(log x): HasSolution %v, certificate %v", res.HasSolution, res.Certificate)
	}

	fb, _ = rdeRecorded(t, "log")
	res = rdeSolve(t, fb, "0", "1/(x^2+1)")
	link = rdeChainHas(res.Certificate, "integration in k[t]")
	if res.HasSolution || link == nil || !strings.Contains(link.Theorem, "Lemma 6.3.2") ||
		!strings.Contains(link.Statement, "has no solution with v in k and c constant") {
		t.Fatalf("D(y) = 1/(x^2+1): HasSolution %v, certificate %v", res.HasSolution, res.Certificate)
	}

	fb, field := rdeRecorded(t, "log")
	res = rdeSolve(t, fb, "0", "t/x")
	if !res.HasSolution {
		t.Fatal("D(y) = t/x has the solution t^2/2")
	}
	poly := rdeRecordedStep(t, field, "rde.poly")
	if poly.Algorithm.Name != "integration in k[t]" || !strings.Contains(poly.Algorithm.Box, "p.211") {
		t.Fatalf("poly step %+v", poly.Algorithm)
	}
}

// NoCancel2 and NoCancel3 (hypertangent t, delta = 2) name their failed tests.
func TestRDENoCancel2And3CertificatesOverHypertangent2c(t *testing.T) {
	for _, tc := range []struct{ f, g, step, theorem string }{
		{"x*t", "t^2", "PolyRischDENoCancel3", "Lemma 6.5.1(iii), p.206"},
		{"t+x", "1", "PolyRischDENoCancel3", "Lemma 6.5.1(iii), p.206"},
		{"x", "t^3+1", "PolyRischDENoCancel2", "Lemma 6.5.1(ii), p.206"},
	} {
		fb, field := rdeRecorded(t, "tan")
		res := rdeSolve(t, fb, tc.f, tc.g)
		c := res.Certificate
		if res.HasSolution || c == nil || !strings.Contains(c.Step, tc.step) || c.Theorem != tc.theorem {
			t.Fatalf("Dy + (%s)y = %s: HasSolution %v, certificate %v", tc.f, tc.g, res.HasSolution, c)
		}
		if rdeRecordedStep(t, field, "rde.poly").Algorithm.Name != tc.step {
			t.Fatalf("Dy + (%s)y = %s: the polynomial step must be named for the box that ran", tc.f, tc.g)
		}
	}
}

// PolyRischDENoCancel2 with b = 0 (Dq = c over a nonlinear t) and the continuations of NoCancel2
// (an equation over k) and NoCancel3 (the resonant cancellation case, Chapter 8 inside).
func TestRDENonLinearContinuationCertificates2c(t *testing.T) {
	fb, _ := rdeRecorded(t, "tan")
	res := rdeSolve(t, fb, "0", "t")
	if res.HasSolution || res.Certificate == nil || !strings.Contains(res.Certificate.Step, "PolyRischDENoCancel2 with b = 0") ||
		res.Certificate.Theorem != "Lemma 6.5.1(ii), p.206" {
		t.Fatalf("D(y) = tan: certificate %v", res.Certificate)
	}
	// D(y) = t^2 is solved by y = t - x.
	fb, _ = rdeRecorded(t, "tan")
	solved := rdeSolve(t, fb, "0", "t^2")
	if !solved.HasSolution || solved.Certificate != nil {
		t.Fatalf("D(y) = t^2: HasSolution %v, certificate %v", solved.HasSolution, solved.Certificate)
	}

	// NoCancel2 ends in the tuple (h, b0, c0): Dy + x y = 1 over Q(x) has no solution.
	fb, _ = rdeRecorded(t, "tan")
	res = rdeSolve(t, fb, "x", "1")
	c := res.Certificate
	if res.HasSolution || c == nil || !strings.Contains(c.Step, "PolyRischDENoCancel2") ||
		!strings.Contains(c.Statement, "Dy + (x)y = 1 has no solution y in k") || c.Inner == nil {
		t.Fatalf("Dy + xy = 1 over tan: certificate %v", c)
	}

	// NoCancel3 in the resonant case u = m*lambda + lc(b) = 0: the coupled system (6.28) over k.
	for _, f := range []string{"x-t", "x-2*t"} {
		fb, _ = rdeRecorded(t, "tan")
		res = rdeSolve(t, fb, f, "1")
		c = res.Certificate
		if res.HasSolution && f == "x-t" {
			t.Fatalf("Dy + (%s)y = 1 should have no solution", f)
		}
		if res.HasSolution {
			continue
		}
		if c == nil || !strings.Contains(c.Step, "PolyRischDENoCancel3") || !strings.Contains(c.Statement, "u = m*λ(t) + lc(b) = 0") ||
			c.Inner == nil || !strings.Contains(c.Inner.Theorem, "(6.28)") || c.Inner.Inner == nil {
			t.Fatalf("Dy + (%s)y = 1 over tan: certificate %v", f, c)
		}
	}
}

// The field-of-constants tests of Sect. 6.1 (D = 0 on k, so the equation reads b*y = c).
func TestRDEFieldOfConstantsCertificates2c(t *testing.T) {
	D := &DiffOperator{VarDeriv: map[string]*RationalFunc{"t": rationalZero}}
	_, dec, _, cert, err := rischDEChapter6(rationalZero, rationalOne, D, nil, "t", 0)
	if err != nil || dec != rdeDecidedNoSolution || cert == nil || cert.Step != "RischDE over a field of constants" ||
		!strings.Contains(cert.Statement, "f = 0 and g = 1 != 0") {
		t.Fatalf("decision %v, certificate %v, error %v", dec, cert, err)
	}
	// An exponential over constants: the coefficient of t^0 in Dy = 1 is the equation 0*y = 1 in k.
	D = &DiffOperator{VarDeriv: map[string]*RationalFunc{"t": NewRationalFunc(NewPolyVar("t"), polyOne)}}
	_, dec, _, cert, err = rischDEChapter6(rationalZero, rationalOne, D, nil, "t", 0)
	if err != nil || dec != rdeDecidedNoSolution || cert == nil || !strings.Contains(cert.Step, "PolyRischDECancelExp") ||
		cert.Inner == nil || cert.Inner.Step != "RischDE over a field of constants" ||
		!strings.Contains(cert.Inner.Statement, "b = 0 and c = 1 != 0") {
		t.Fatalf("decision %v, certificate %v, error %v", dec, cert, err)
	}
}

// Every box the records name has its recipe registered for the BOXES section of the report, and the
// report renders the recorded steps.
func TestStepsRDEBoxSummariesAreRegistered2c(t *testing.T) {
	for _, name := range []string{"RischDE", "WeakNormalizer", "RdeNormalDenominator", "RdeBoundDegreeBase", "RdeBoundDegreeExp",
		"SPDE", "PolyRischDENoCancel1", "PolyRischDENoCancel2", "IntegrateHyperexponentialPolynomial"} {
		sum := stepsBoxSummaries[name]
		if sum == "" || !strings.Contains(sum, "(p.") {
			t.Fatalf("box %s: summary %q", name, sum)
		}
	}
	rep, err := IntegrateSteps("x*exp(x)", "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatal(err)
	}
	text := RenderStepsText(rep)
	for _, want := range []string{"IntegrateHyperexponentialPolynomial", "RdeNormalDenominator", "PolyRischDENoCancel1", "BOXES"} {
		if !strings.Contains(text, want) {
			t.Fatalf("the rendered report lacks %q", want)
		}
	}
}

// Ex 5.9.1 (p.162), through IntegrateSteps: the power t2^1 has a_1 = tan^3 x + (x+1)tan^2 x + tan x + x + 2
// and v_1 = tan x + x, found by the Risch DE of Ex 6.5.1 (p.208), whose NoCancel1 table is recorded
// below the power. (The tower names the tangent u1; the values are compared as elements of the
// tangent tower with u1 renamed t.)
func TestStepsEx509PowerAndTable2c(t *testing.T) {
	rep, err := IntegrateSteps("(tan(x)^3 + (x+1)*tan(x)^2 + tan(x) + x + 2)*exp(tan(x)) + 1/(x^2+1)", "x", AlgebraicLogDisplayExplicit)
	if err != nil {
		t.Fatal(err)
	}
	power := k3Steps(rep.Derivation.Steps, "exp.poly.i1")
	if len(power) == 0 {
		t.Fatal("no step for the power t^1")
	}
	fb := rjcsr3Field(t, "tan")
	inTan := func(s string) string { return strings.ReplaceAll(s, "u1", "t") }
	rdeSame(t, fb, "v_i", inTan(k3Named(t, power[0], power[0].Output, "v_i")), "t+x")
	rdeSame(t, fb, "a_i", inTan(k3Named(t, power[0], power[0].Input, "a_i")), "t^3+(x+1)*t^2+t+x+2")
	polys := k3Steps(power[0].Children, "rde.poly")
	if len(polys) != 1 || polys[0].Algorithm.Name != "PolyRischDENoCancel1" {
		t.Fatalf("poly steps %+v", polys)
	}
	rows := rdeRows(t, polys[0])
	if len(rows) != 2 || rows[0]["m"] != "1" || rows[1]["m"] != "0" || rows[1]["n"] != "-1" {
		t.Fatalf("rows %v", rows)
	}
	rdeSame(t, fb, "row 1 c", inTan(rows[0]["c"]), "x*t^2+x+1")
	rdeSame(t, fb, "row 2 q", inTan(rows[1]["q"]), "t+x")
}

// RischDERational and RischDEPoly hand the driver's certificate to their callers too.
func TestRDEPolynomialEntryPointsCarryCertificates2c(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	inX := func(s string) *PolyOverField {
		r := mustParseRational(t, s)
		return convertPolyMVToPolyOverField(r.Num, "x")
	}
	// Dy + y = 1/x: e_n = x does not divide d_n h^2 = 1.
	res, err := RischDERational(inX("1"), inX("1"), inX("1"), inX("x"), D, "x")
	if err != nil || res.HasSolution || res.Certificate == nil ||
		!strings.Contains(res.Certificate.Step, "RdeNormalDenominator") {
		t.Fatalf("RischDERational: %+v, %v", res, err)
	}
	// Dy - 2x y = 1 (polynomial route): the bound n = 0, NoCancel1 with m = -1.
	poly, err := RischDEPoly(inX("-2*x"), inX("1"), D, "x")
	if err != nil || poly.HasSolution || poly.Certificate == nil ||
		!strings.Contains(poly.Certificate.Step, "PolyRischDENoCancel1") || !strings.Contains(poly.Certificate.Statement, "m = -1 < 0") {
		t.Fatalf("RischDEPoly: %+v, %v", poly, err)
	}
}
