package polynomial

import "testing"

// Ferratica-zm7jq: root sums over a quadratic in the exact check of an answer.

// ringPolyIn reads src as a polynomial in v whose coefficients are fractions in the other symbols. The
// residue variable z is read as a parameter.
func ringPolyIn(t *testing.T, src, v string) *PolyOverField {
	t.Helper()
	fb := NewFieldBuilderWithParams("x", []string{"t", "s", "z", "a", "b"})
	p, err := rationalToPolyOverFieldExact(rjcsr3RF(t, fb, src), v)
	if err != nil {
		t.Fatalf("%s: %v", src, err)
	}
	return p
}

// rootSumTowers are towers without a radical, with the parameters a and b.
func rootSumTowers(t *testing.T) map[string]*FieldBuilder {
	t.Helper()
	towers := map[string]*FieldBuilder{}
	for name, adjoin := range map[string]func(fb *FieldBuilder) error{
		"logarithm":   func(fb *FieldBuilder) error { return fb.Field.AddLogExtension(rjcsr3RF(t, fb, "x"), "t") },
		"exponential": func(fb *FieldBuilder) error { return fb.Field.AddExpExtension(rjcsr3RF(t, fb, "x"), "t") },
		"tangent": func(fb *FieldBuilder) error {
			_, _, err := fb.Field.AddTanExtension(rjcsr3RF(t, fb, "x"), "t")
			return err
		},
	} {
		fb := NewFieldBuilderWithParams("x", []string{"a", "b"})
		if err := adjoin(fb); err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		towers[name] = fb
	}
	return towers
}

func rootSumCertified(t *testing.T, fb *FieldBuilder, terms []LogPart, f *RationalFunc) (bool, string) {
	t.Helper()
	top := fb.Field.GetTopVariable()
	res := &IntegrationResult{RationalPartNum: NewPolyOverFieldZero(), RationalPartDen: NewPolyOverFieldConst(rationalOne), LogParts: terms, IsElementary: true}
	ver, why := verifyInMixedTower(res, convertPolyMVToPolyOverField(f.Num, top), convertPolyMVToPolyOverField(f.Den, top), fb.Field)
	return ver != nil && ver.Certifies(), why
}

// Over z^2 = a the sum of z*log(t+z) has the derivative -2*a*D(t)/(t^2-a), and over the split quadratic
// (z-2)*(z+3) a root sum is two logarithms, whose derivatives are formed without this check.
func TestRootSumRingCheckCertifiesExactlyTheAntiderivatives(t *testing.T) {
	for name, fb := range rootSumTowers(t) {
		D := fb.Field.DerivOp
		read := func(src string) *RationalFunc { return rjcsr3RF(t, fb, src) }
		logDerivative := func(v string) *RationalFunc { return D.DerivRationalFunc(read(v)).Div(read(v)) }
		for _, c := range []struct {
			title string
			terms []LogPart
			f     *RationalFunc
		}{
			{"z*log(t+z) over z^2-a",
				[]LogPart{{CoeffPoly: ringPolyIn(t, "z^2-a", "z"), ArgPoly: ringPolyIn(t, "t+z", "t")}},
				read("-2*a/(t^2-a)").Mul(D.DerivRationalFunc(read("t")))},
			{"the same over b*z^2-a*b",
				[]LogPart{{CoeffPoly: ringPolyIn(t, "b*z^2-a*b", "z"), ArgPoly: ringPolyIn(t, "t+z", "t")}},
				read("-2*a/(t^2-a)").Mul(D.DerivRationalFunc(read("t")))},
			{"a split quadratic",
				[]LogPart{{CoeffPoly: ringPolyIn(t, "(z-2)*(z+3)", "z"), ArgPoly: ringPolyIn(t, "a*t^2+z*x*t+b*z^2", "t")}},
				read("2").Mul(logDerivative("a*t^2+2*x*t+4*b")).Sub(read("3").Mul(logDerivative("a*t^2-3*x*t+9*b")))},
			{"a coefficient other than the root",
				[]LogPart{{CoeffPoly: ringPolyIn(t, "(z-2)*(z+3)", "z"), RootCoeffPoly: ringPolyIn(t, "a*z^2+1", "z"), ArgPoly: ringPolyIn(t, "t+z*x", "t")}},
				read("4*a+1").Mul(logDerivative("t+2*x")).Add(read("9*a+1").Mul(logDerivative("t-3*x")))},
			{"an argument with a denominator",
				[]LogPart{{CoeffPoly: ringPolyIn(t, "(z-2)*(z+3)", "z"), ArgPoly: ringPolyIn(t, "t/(x+z)+z", "t")}},
				read("2").Mul(logDerivative("t/(x+2)+2")).Sub(read("3").Mul(logDerivative("t/(x-3)-3")))},
			{"two root sums and a logarithm",
				[]LogPart{
					{CoeffPoly: ringPolyIn(t, "z^2-a", "z"), ArgPoly: ringPolyIn(t, "t+z", "t")},
					{CoeffPoly: ringPolyIn(t, "z^2-z-b", "z"), ArgPoly: ringPolyIn(t, "x", "t")},
					{CoeffPoly: NewPolyOverFieldConst(read("b")), ArgPoly: ringPolyIn(t, "t+x", "t")},
				},
				// the roots of z^2-z-b add up to 1
				read("-2*a/(t^2-a)").Mul(D.DerivRationalFunc(read("t"))).Add(read("1/x")).Add(read("b").Mul(logDerivative("t+x")))},
		} {
			if ok, why := rootSumCertified(t, fb, c.terms, c.f.Simplify()); !ok {
				t.Errorf("%s, %s: not certified: %s", name, c.title, why)
			}
			for _, wrong := range []string{"1", "a", "1/x", "t", "b/(t^2-a)"} {
				if ok, _ := rootSumCertified(t, fb, c.terms, c.f.Add(read(wrong)).Simplify()); ok {
					t.Errorf("%s, %s: certified for the integrand plus %s", name, c.title, wrong)
				}
			}
			if ok, _ := rootSumCertified(t, fb, c.terms, c.f.Neg()); ok {
				t.Errorf("%s, %s: certified for the negative of the integrand", name, c.title)
			}
		}
	}
}

// Over a radical s the trace and the norm are taken in the ring of the tower: over z^2 = 2 the sum of
// z*log(s*t+z) has the derivative -4*D(s*t)/(s^2*t^2-2).
func TestRootSumRingCheckOverARadical(t *testing.T) {
	for _, tower := range functionRelationTowers {
		fb := functionRelationField(t, tower)
		D := fb.Field.DerivOp
		terms := []LogPart{{CoeffPoly: ringPolyIn(t, "z^2-2", "z"), ArgPoly: ringPolyIn(t, "s*t+z", "t")}}
		f := D.DerivRationalFunc(rjcsr3RF(t, fb, "s*t")).Mul(rjcsr3RF(t, fb, "-4/(s^2*t^2-2)")).Simplify()
		if ok, why := rootSumCertified(t, fb, terms, f); !ok {
			t.Errorf("%s: not certified: %s", tower.name, why)
		}
		if ok, _ := rootSumCertified(t, fb, terms, f.Add(rjcsr3RF(t, fb, "s")).Simplify()); ok {
			t.Errorf("%s: certified for the integrand plus s", tower.name)
		}
	}
}

func TestRootSumRingCheckDeclines(t *testing.T) {
	for name, fb := range rootSumTowers(t) {
		for title, lp := range map[string]LogPart{
			"a cubic":                         {CoeffPoly: ringPolyIn(t, "z^3-a", "z"), ArgPoly: ringPolyIn(t, "t+z", "t")},
			"a double root":                   {CoeffPoly: ringPolyIn(t, "z^2-2*a*z+a^2", "z"), ArgPoly: ringPolyIn(t, "t+z", "t")},
			"a residue that varies":           {CoeffPoly: ringPolyIn(t, "z^2-x", "z"), ArgPoly: ringPolyIn(t, "t+z", "t")},
			"a coefficient that varies":       {CoeffPoly: ringPolyIn(t, "z^2-a", "z"), RootCoeffPoly: ringPolyIn(t, "x*z", "z"), ArgPoly: ringPolyIn(t, "t+z", "t")},
			"an argument zero at one root":    {CoeffPoly: ringPolyIn(t, "(z-2)*(z+3)", "z"), ArgPoly: ringPolyIn(t, "(z-2)*t", "t")},
			"an arctangent":                   {CoeffPoly: ringPolyIn(t, "z^2-a", "z"), ArgPoly: ringPolyIn(t, "t+z", "t"), IsArctan: true},
			"a symbol the field does not own": {CoeffPoly: ringPolyIn(t, "z^2-a", "z"), ArgPoly: ringPolyIn(t, "t+z*s", "t")},
		} {
			check, why := newMixedTowerRingCheck(fb.Field, true)
			if why != "" {
				t.Fatalf("%s: no ring: %s", name, why)
			}
			if _, why := check.rootSum(lp); why == "" {
				t.Errorf("%s: %s was accepted", name, title)
			}
		}
	}
}

// The core answers these with a root sum whose coefficients carry parameters. The check over the whole
// coefficient field is skipped for its cost, and x*cos(x)/(a+b*sin(x))^2 then came back "unsupported" with the
// right antiderivative printed.
func TestParametricQuadraticRootSumIsCertified(t *testing.T) {
	for _, integrand := range []string{
		"x*cos(x)/(a+b*sin(x))^2",
		"x*sin(x)/(a+b*cos(x))^2",
		"x*cos(3*x)/(a+b*sin(3*x))^2",
		"(x+1)*cos(x)/(a+b*sin(x))^2+x",
	} {
		t.Run(integrand, func(t *testing.T) { batch14CheckRow(t, integrand, []string{"a", "b"}) })
	}
}
