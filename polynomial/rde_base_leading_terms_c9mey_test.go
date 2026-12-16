package polynomial

import (
	"fmt"
	"math/rand"
	"strings"
	"testing"
	"time"

	"ferratica/internal/loadbudget"
)

// Ferratica-c9mey: RUBI 1.3.2 lines 615 and 616, P^m*Q^n*R/x^k with symbolic m, n over nine
// parameters, ran past ten minutes. The exact core reached the base Risch DE at once and then spent all its
// time in the Gauss-Jordan elimination of solveConstantBaseRDEByCoefficients, which starts at the lowest
// degree. Back substitution from the top degree (Bronstein Corollary 6.3.1 p.199, Sect. 6.5 p.207) takes
// milliseconds.

// c9meyParams are the parameters of the two rows.
var c9meyParams = []string{"a", "b", "c", "d", "e", "f", "g", "m", "n"}

const (
	c9meyRow615 = "(a+b*x+c*x^2)^m*(d+e*x+f*x^2+g*x^3)^n*(-a*d+(b*d*m+a*e*n)*x+(c*d+b*e+a*f+2*c*d*m+b*e*m+b*e*n+2*a*f*n)*x^2+(2*c*e+2*b*f+2*a*g+2*c*e*m+b*f*m+c*e*n+2*b*f*n+3*a*g*n)*x^3+(3*c*f+3*b*g+2*c*f*m+b*g*m+2*c*f*n+3*b*g*n)*x^4+c*g*(4+2*m+3*n)*x^5)/x^2"
	c9meyRow616 = "(a+b*x+c*x^2)^m*(d+e*x+f*x^2+g*x^3)^n*(-2*a*d+(-b*d-a*e+b*d*m+a*e*n)*x+(2*c*d*m+b*e*m+b*e*n+2*a*f*n)*x^2+(c*e+b*f+a*g+2*c*e*m+b*f*m+c*e*n+2*b*f*n+3*a*g*n)*x^3+(2*c*f+2*b*g+2*c*f*m+b*g*m+2*c*f*n+3*b*g*n)*x^4+c*g*(3+2*m+3*n)*x^5)/x^3"
)

// c9meyCases are the two rows and variations: a pole away from the origin, and numeric coefficients. Each
// answer is the hand-made primitive whose derivative is the integrand.
var c9meyCases = []struct {
	integrand, primitive string
	params               []string
}{
	{c9meyRow615, "(a+b*x+c*x^2)^(1+m)*(d+e*x+f*x^2+g*x^3)^(1+n)/x", c9meyParams},
	{c9meyRow616, "(a+b*x+c*x^2)^(1+m)*(d+e*x+f*x^2+g*x^3)^(1+n)/x^2", c9meyParams},
	{ // (x - h) in place of x, quadratic times linear base.
		"(a+b*x+c*x^2)^m*(d+e*x)^n*((1+m)*(b+2*c*x)*(d+e*x)*(x-h)+(1+n)*e*(a+b*x+c*x^2)*(x-h)-(a+b*x+c*x^2)*(d+e*x))/(x-h)^2",
		"(a+b*x+c*x^2)^(1+m)*(d+e*x)^(1+n)/(x-h)", []string{"a", "b", "c", "d", "e", "h", "m", "n"},
	},
	{
		"(1+x+x^2)^m*(2+x^3)^n*((1+m)*(1+2*x)*(2+x^3)*x+3*(1+n)*x^3*(1+x+x^2)-(1+x+x^2)*(2+x^3))/x^2",
		"(1+x+x^2)^(1+m)*(2+x^3)^(1+n)/x", []string{"m", "n"},
	},
}

func init() {
	for i, tc := range c9meyCases {
		BLRegisterSubprocCase(fmt.Sprintf("symbolic-power-product-pole-c9mey-%d", i), func(t *testing.T) {
			out, err := IntegrateExpr(tc.integrand, "x", &IntegrateOptions{Params: tc.params, AllowSplit: true, AllowHeuristics: true, Verify: true})
			if err != nil || out == nil {
				t.Fatalf("%s: %v", tc.integrand, err)
			}
			if out.Status != IntegrationStatusSuccess {
				t.Fatalf("%s is elementary, got status %q, answer %q", tc.integrand, out.Status, out.Formatted)
			}
			if !RubiResultEquivalent(tc.integrand, "x", out.Formatted, tc.primitive) {
				t.Fatalf("%s: %q does not differ from %q by a constant", tc.integrand, out.Formatted, tc.primitive)
			}
			// Control: a scaled copy of the same answer must be refused.
			if RubiResultEquivalent(tc.integrand, "x", "11/10*("+out.Formatted+")", "0") {
				t.Fatalf("%s: the checker accepts 11/10 times the answer", tc.integrand)
			}
		})
	}
}

// Both corpus rows and the variations are answered well inside a minute (ten minutes and more before).
func TestSymbolicPowerProductOverPoleIsElementaryAndFast(t *testing.T) {
	for i := range c9meyCases {
		t.Run(fmt.Sprint(i), func(t *testing.T) {
			BLRunBounded(t, fmt.Sprintf("symbolic-power-product-pole-c9mey-%d", i), loadbudget.Scale(90*time.Second))
		})
	}
}

// c9meyPoly reads a polynomial in x over Q(params). mustParseRational refuses an expression that is identically
// zero, so src is read next to a marker power that is subtracted again.
func c9meyPoly(t *testing.T, src string) *PolyOverField {
	t.Helper()
	const marker = 40
	p := convertPolyMVToPolyOverField(mustParseRational(t, fmt.Sprintf("x^%d+(%s)", marker, src)).Num, "x")
	return normalizePolyOverFieldInput(p.Sub(NewPolyOverFieldMonomial("x", rationalOne, marker)))
}

// The base equation of line 615, solved directly: y = P*Q for d*y' + a*y = b with
// d = x*P*Q, a = x*(m*P'*Q + n*P*Q') - P*Q.
func TestConstantBaseRDETopDownNineParameters(t *testing.T) {
	const pq = "(a+b*x+c*x^2)*(d+e1*x+f*x^2+g*x^3)"
	const w = "(m*(b+2*c*x)*(d+e1*x+f*x^2+g*x^3)+n*(a+b*x+c*x^2)*(e1+2*f*x+3*g*x^2))"
	const dpq = "((b+2*c*x)*(d+e1*x+f*x^2+g*x^3)+(a+b*x+c*x^2)*(e1+2*f*x+3*g*x^2))"
	d := c9meyPoly(t, "x*"+pq)
	a := c9meyPoly(t, "x*"+w+"-"+pq)
	b := c9meyPoly(t, pq+"*(x*"+dpq+"+x*"+w+"-"+pq+")")
	start := time.Now()
	y, has, decided := solveConstantBaseRDEByCoefficients(d, a, b, "x", 5)
	if !decided || !has {
		t.Fatalf("decided=%v hasSolution=%v, want the solution P*Q", decided, has)
	}
	got, err := PolyOverFieldToRationalFuncMultivariate(y)
	if err != nil {
		t.Fatal(err)
	}
	if !got.Sub(mustParseRational(t, pq)).Simplify().IsZero() {
		t.Fatalf("y = %s, want P*Q", got.String())
	}
	if elapsed := time.Since(start); elapsed > loadbudget.Scale(20*time.Second) {
		t.Fatalf("took %v", elapsed)
	}
}

// The vanishing diagonal of Corollary 6.3.1 (iii): deg a = deg d - 1 and -lc(a)/lc(d) = i in 0..n leaves the
// coefficient of x^i free. Every instance is computed by hand.
func TestConstantBaseRDETopDownVanishingDiagonal(t *testing.T) {
	for _, tc := range []struct {
		name, d, a, b string
		n             int
		has           bool
		want          string
	}{
		// x*y' - 2*y kills x^2: the homogeneous solution is dropped (free coefficient 0).
		{"kernel", "x", "-2", "x^3 - p*x", 3, true, "x^3 + p*x"},
		// The row of the free coefficient reads 0 = p.
		{"row of the free coefficient fails", "x", "-2", "p*x^2", 3, false, ""},
		// (x^2+1)*y' - 2*x*y: y = p*x^2 + q*x + r gives -q*x^2 + 2*(p-r)*x + q. The free coefficient of x^2 is 0
		// because x^2+1 is in the kernel.
		{"kernel with lower terms", "x^2+1", "-2*x", "-q*x^2 + 2*(p-r)*x + q", 2, true, "q*x + r - p"},
		// (x^2+1)*y' - (2*x+1)*y: no polynomial kernel, so a lower row fixes the free coefficient.
		// y = p*x^2 + q*x + r: (x^2+1)*(2*p*x+q) - (2*x+1)*(p*x^2+q*x+r)
		//   = (-q-p)*x^2 + (2*p-2*r-q)*x + q - r.
		{"free coefficient fixed below", "x^2+1", "-2*x-1", "(-q-p)*x^2 + (2*p-2*r-q)*x + q - r", 2, true, "p*x^2 + q*x + r"},
		// (x^3+x)*y' - (2*x^2+1)*y for y = s*x^2 + q*x + r is -q*x^3 + (s-2*r)*x^2 + 0*x - r.
		{"fixed below by two rows", "x^3+x", "-2*x^2-1", "p", 2, true, "-2*p*x^2 - p"},
		{"fixed below, then inconsistent", "x^3+x", "-2*x^2-1", "p*x", 2, false, ""},
		// a = 0: y' = b, the constant is free.
		{"a = 0", "1", "0", "3*p*x^2 + q", 3, true, "p*x^3 + q*x"},
		// The right side reaches above every column.
		{"degree of b too large", "x", "-2", "x^5", 3, false, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			y, has, decided := solveConstantBaseRDEByCoefficients(c9meyPoly(t, tc.d), c9meyPoly(t, tc.a), c9meyPoly(t, tc.b), "x", tc.n)
			if !decided || has != tc.has {
				t.Fatalf("decided=%v hasSolution=%v, want a decided %v", decided, has, tc.has)
			}
			if !has {
				return
			}
			got, err := PolyOverFieldToRationalFuncMultivariate(y)
			if err != nil {
				t.Fatal(err)
			}
			if !got.Sub(mustParseRational(t, tc.want)).Simplify().IsZero() {
				t.Fatalf("y = %s, want %s", got.String(), tc.want)
			}
		})
	}
}

// Differential test against Gauss-Jordan elimination on the same coefficient system: same verdict and, when
// solvable, the same solution. A third of the instances have a vanishing diagonal entry. Half are built from a
// solution, and every fourth of those has one coefficient of b perturbed afterwards. The leading coefficient of d is
// 1, a number, a parameter or a sum of parameters, and every fifth equation is divided by p+q.
func TestConstantBaseRDETopDownMatchesGaussJordan(t *testing.T) {
	rng := rand.New(rand.NewSource(20261202))
	coeff := func() string {
		return []string{"0", "1", "-1", "2", "p", "-3", "q", "p-q"}[rng.Intn(8)]
	}
	polyOf := func(deg int, lead string) string {
		parts := []string{fmt.Sprintf("(%s)*x^%d", lead, deg)}
		for j := deg - 1; j >= 0; j-- {
			parts = append(parts, fmt.Sprintf("(%s)*x^%d", coeff(), j))
		}
		return strings.Join(parts, "+")
	}
	solved, refuted := 0, 0
	for round := 0; round < 400; round++ {
		n := rng.Intn(5)
		degD := rng.Intn(4)
		lead := []string{"1", "-2", "3", "p", "p+q"}[rng.Intn(5)]
		dSrc := polyOf(degD, lead)
		aSrc := "0"
		switch {
		case degD > 0 && round%3 == 0:
			aSrc = polyOf(degD-1, fmt.Sprintf("%d*(%s)", -rng.Intn(n+1), lead)) // a vanishing diagonal entry
		case round%3 == 1:
			aSrc = polyOf(rng.Intn(4), "p")
		case degD > 0:
			aSrc = polyOf(rng.Intn(degD), coeff())
		}
		d, a := c9meyPoly(t, dSrc), c9meyPoly(t, aSrc)
		b := c9meyPoly(t, polyOf(rng.Intn(8), "1"))
		if round%2 == 0 {
			y := c9meyPoly(t, polyOf(n, coeff()))
			yp, err := y.Differentiate()
			if err != nil {
				t.Fatal(err)
			}
			b = normalizePolyOverFieldInput(d.Mul(yp).Add(a.Mul(y)))
			if round%8 == 0 {
				b = normalizePolyOverFieldInput(b.Add(c9meyPoly(t, fmt.Sprintf("x^%d", rng.Intn(n+degD+1)))))
			}
		}
		if round%5 == 0 {
			// A constant with a denominator; c9meyPoly keeps the numerator of its argument only.
			scale := NewPolyOverFieldConst(mustParseRational(t, "1/(p+q)"))
			d, a, b = normalizePolyOverFieldInput(d.Mul(scale)), normalizePolyOverFieldInput(a.Mul(scale)), normalizePolyOverFieldInput(b.Mul(scale))
		}
		if b.IsZero() {
			continue // the homogeneous equation; the driver answers y = 0 before it gets here
		}
		got, has, decided := solveConstantBaseRDEByCoefficients(d, a, b, "x", n)
		if !decided {
			t.Fatalf("round %d: (%s)*y' + (%s)*y = %v, n=%d: not decided", round, dSrc, aSrc, b, n)
		}
		want, wantHas := c9meyGaussJordan(t, d, a, b, n)
		// The elimination alone: the specialization test in front of it decides most unsolvable systems.
		direct, decision := solveBaseRDETopDown(baseRDEColumns(d, a, "x", n), b, max(d.Degree()-1, c9meyDegree(a)))
		if decision == rdeUndecided || (decision == rdeSolved) != wantHas {
			t.Fatalf("round %d: (%s)*y' + (%s)*y = %v, n=%d: the elimination alone gives decision %v, Gauss-Jordan hasSolution=%v", round, dSrc, aSrc, b, n, decision, wantHas)
		}
		for i := range direct {
			if !direct[i].Sub(want[i]).Simplify().IsZero() {
				t.Fatalf("round %d: (%s)*y' + (%s)*y = %v, n=%d: the elimination alone gives %v for x^%d, Gauss-Jordan %v", round, dSrc, aSrc, b, n, direct[i], i, want[i])
			}
		}
		if has != wantHas {
			t.Fatalf("round %d: (%s)*y' + (%s)*y = %v, n=%d: hasSolution=%v, Gauss-Jordan says %v", round, dSrc, aSrc, b, n, has, wantHas)
		}
		if !has {
			refuted++
			continue
		}
		solved++
		for i := 0; i <= n; i++ {
			if !getCoeffAtDegree(got, i).Sub(want[i]).Simplify().IsZero() {
				t.Fatalf("round %d: (%s)*y' + (%s)*y = %v, n=%d: y = %v, Gauss-Jordan coefficient of x^%d is %v", round, dSrc, aSrc, b, n, got, i, want[i])
			}
		}
	}
	if solved < 100 || refuted < 100 {
		t.Fatalf("the sample is one-sided: %d solvable, %d refuted", solved, refuted)
	}
}

// c9meyDegree is deg p, -1 for p = 0.
func c9meyDegree(p *PolyOverField) int {
	if p.IsZero() {
		return -1
	}
	return p.Degree()
}

// c9meyGaussJordan solves the coefficient system of d*y' + a*y = b, deg y <= n, by SolveLinearSystemAugmented.
func c9meyGaussJordan(t *testing.T, d, a, b *PolyOverField, n int) ([]*RationalFunc, bool) {
	t.Helper()
	const height = 12
	aug := NewRFMatrix(height, n+2)
	for i := 0; i <= n; i++ {
		for j := 0; j < height; j++ {
			e := NewRationalFuncFromInt(0)
			if j-i+1 >= 0 && i > 0 {
				e = e.Add(getCoeffAtDegree(d, j-i+1).Mul(NewRationalFuncFromInt(i)))
			}
			if j-i >= 0 {
				e = e.Add(getCoeffAtDegree(a, j-i))
			}
			aug.Set(j, i, e.Simplify())
		}
	}
	for j := 0; j < height; j++ {
		aug.Set(j, n+1, getCoeffAtDegree(b, j).Simplify())
	}
	sol, err := SolveLinearSystemAugmented(aug)
	if err != nil {
		if !strings.Contains(err.Error(), "inconsistent") {
			t.Fatal(err)
		}
		return nil, false
	}
	return sol, true
}
