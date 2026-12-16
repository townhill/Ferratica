package polynomial

import "testing"

// Ferratica-x6nfz: if f = sum m_i*eta_i + Dz/z, the residues of f at the poles that no
// eta_i shares are residues of Dz/z, hence integers (Bronstein p.176, Exercise 4.2: f = Du/u is
// simple and every root of the Rothstein-Trager resultant is an integer). residuesRefuteLogDerivative
// computes the monic polynomial whose roots are those residues; integer roots give INTEGER
// coefficients (Vieta), so a rational non-integer coefficient refutes, not only an irrational one.
// The base refuter compared only the residue SUM: -x*a^2/(x^2*a^2+1) has residues -1/2, -1/2 at
// +-i/a with sum -1, and the question -x*a^2/(x^2*a^2+1) = j*(m/x) + Dz/z stayed undecided on the
// RUBI 5.3.6 rows 367-369 and in x^m*exp(x)/sqrt(1+x^2), each time followed by the legacy search.

func x6nfzHalfResidueAlpha() *RationalFunc { // -x*a^2/(x^2*a^2+1)
	v := klbosVar
	a2 := v("a").Mul(v("a"))
	return v("x").Mul(a2).Neg().Div(a2.Mul(v("x")).Mul(v("x")).Add(rationalOne)).Simplify()
}

// Rational non-integer residues at a pole of the top generator that eta does not share.
func TestX6nfzResidueTestRefutesRationalNonIntegerResidues(t *testing.T) {
	field := klbosTower(t)
	k := klbosCoeffField(t, field, "t5", "t4") // k = Q(params)(x)(t1, t2, t4)
	v := klbosVar
	D := field.DerivOp
	P := v("c").Add(v("d").Mul(v("t4"))) // c + d*x^n
	Q := v("a").Add(v("b").Mul(v("t4"))) // a + b*x^n
	logDer := func(u *RationalFunc) *RationalFunc { return D.DerivRationalFunc(u).Div(u).Simplify() }
	half := rationalOne.Div(klbosInt(2))
	eta := v("p").Mul(logDer(Q))

	for name, alpha := range map[string]*RationalFunc{
		"3/2 at c+d*x^n":                klbosInt(3).Mul(half).Mul(logDer(P)),
		"-1/2 at c+d*x^n plus 4*eta":    half.Neg().Mul(logDer(P)).Add(klbosInt(4).Mul(eta)),
		"1/3 at c+d*x^n, 2 at a+b*x^n":  rationalOne.Div(klbosInt(3)).Mul(logDer(P)).Add(klbosInt(2).Mul(logDer(Q))),
		"5/2 at c+d*x^n and 1 at x^n+1": klbosInt(5).Mul(half).Mul(logDer(P)).Add(logDer(v("t4").Add(rationalOne))),
	} {
		t.Run(name, func(t *testing.T) {
			if !k.residuesRefuteLogDerivative(alpha.Simplify(), eta) {
				t.Fatalf("alpha = %v has a rational non-integer residue at an unshared pole: must be refuted", alpha)
			}
		})
	}

	// Controls: integer residues at the unshared poles. Each is m*eta + Dz/z for some m and z.
	for name, alpha := range map[string]*RationalFunc{
		"3 at c+d*x^n":                   klbosInt(3).Mul(logDer(P)),
		"-2 at c+d*x^n plus 5*eta":       klbosInt(-2).Mul(logDer(P)).Add(klbosInt(5).Mul(eta)),
		"4 at c+d*x^n":                   logDer(P.Mul(P)).Add(logDer(P.Mul(P))),
		"1 at c+d*x^n and -1 at x^n+1":   logDer(P).Sub(logDer(v("t4").Add(rationalOne))),
		"a half-residue shared with eta": half.Mul(logDer(Q)), // m*eta can cancel it: not decided here
	} {
		t.Run("control "+name, func(t *testing.T) {
			if k.residuesRefuteLogDerivative(alpha.Simplify(), eta) {
				t.Fatalf("alpha = %v was refuted", alpha)
			}
		})
	}
}

// The base field: the residue SUM of -x*a^2/(x^2*a^2+1) is the integer -1, but each residue is -1/2.
func TestX6nfzBaseRefutationReadsEachResidue(t *testing.T) {
	field := klbosTower(t)
	k := klbosCoeffField(t, field, "t1", "x") // Q(params)(x)
	if !k.base {
		t.Fatal("expected the base field")
	}
	v := klbosVar
	x := v("x")
	etas := []*RationalFunc{v("m").Div(x), v("n").Div(x)}
	alpha := x6nfzHalfResidueAlpha()
	if !k.refuteParametricLogDerivative(alpha, etas) {
		t.Fatalf("%v = j*(m/x) + l*(n/x) + Dz/z must be refuted (residues -1/2)", alpha)
	}
	if !k.refuteParametricLogDerivative(alpha, nil) {
		t.Fatalf("%v = Dz/z must be refuted (residues -1/2)", alpha)
	}

	// Controls with solutions.
	twice := klbosInt(2).Mul(alpha)                                            // z = 1/(1+a^2*x^2)
	mixed := klbosInt(3).Mul(etas[0]).Sub(klbosInt(2).Mul(etas[1])).Add(twice) // 3*(m/x) - 2*(n/x) + ...
	withX := twice.Add(rationalOne.Div(x))                                     // z = x/(1+a^2*x^2)
	cubed := klbosInt(-6).Mul(alpha)                                           // z = (1+a^2*x^2)^3
	for name, alpha := range map[string]*RationalFunc{
		"z = 1/(1+a^2*x^2)":          twice,
		"3*(m/x) - 2*(n/x) + D(z)/z": mixed,
		"z = x/(1+a^2*x^2)":          withX,
		"z = (1+a^2*x^2)^3":          cubed,
	} {
		t.Run("control "+name, func(t *testing.T) {
			if k.refuteParametricLogDerivative(alpha.Simplify(), etas) {
				t.Fatalf("%v has a solution and was refuted", alpha)
			}
		})
	}
}

// The question the RUBI rows asked, through the descent under the hyperexponential top x^m: the
// question in Q(params)(x) has the two etas n/x and m/x.
func TestX6nfzParametricQuestionUnderHyperexponentialTop(t *testing.T) {
	field := klbosTower(t)
	k := klbosCoeffField(t, field, "t4", "t2") // Q(params)(x)(t1, t2), t2 = x^m
	v := klbosVar
	x := v("x")
	eta := v("n").Div(x)
	if _, d := k.parametricLogDerivative(x6nfzHalfResidueAlpha(), eta); d != rdeDecidedNoSolution {
		t.Fatalf("parametricLogDerivative = %v, want decided no solution", d)
	}
	// Control: 3*(n/x) + D(x^m/(1+a^2*x^2))/(x^m/(1+a^2*x^2)) has a solution.
	alpha := klbosInt(3).Mul(eta).Add(v("m").Div(x)).Add(klbosInt(2).Mul(x6nfzHalfResidueAlpha())).Simplify()
	if _, d := k.parametricLogDerivative(alpha, eta); d == rdeDecidedNoSolution {
		t.Fatalf("%v = 3*(n/x) + Dz/z with z = x^m/(1+a^2*x^2) was decided to have no solution", alpha)
	}
}

// Over Q(i)(x) the base inputs need not be free of i; the residue test still reads each residue.
func TestX6nfzResiduesWithAlgebraicConstantI(t *testing.T) {
	field := NewDifferentialField("x")
	iPoly := NewPolyVar("i")
	if err := field.AddAlgebraicConstant(iPoly.Mul(iPoly).Add(polyOne), "i", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}
	if err := field.AddLogExtension(klbosVar("x"), "t1"); err != nil {
		t.Fatalf("t1 = log(x): %v", err)
	}
	k := klbosCoeffField(t, field, "t1", "x")
	v := klbosVar
	x, i := v("x"), v("i")
	xmi, xpi := x.Sub(i), x.Add(i)
	if !k.refuteParametricLogDerivative(rationalOne.Div(klbosInt(2).Mul(xmi)), nil) {
		t.Fatal("1/(2*(x-i)) has residue 1/2: must be refuted")
	}
	for name, alpha := range map[string]*RationalFunc{
		"1/(x-i)":           rationalOne.Div(xmi),
		"3/(x-i) - 2/(x+i)": klbosInt(3).Div(xmi).Sub(klbosInt(2).Div(xpi)),
		"2x/(x^2+1)":        klbosInt(2).Mul(x).Div(x.Mul(x).Add(rationalOne)),
	} {
		t.Run("control "+name, func(t *testing.T) {
			if k.refuteParametricLogDerivative(alpha.Simplify(), nil) {
				t.Fatalf("%v is a logarithmic derivative and was refuted", alpha)
			}
		})
	}
}
