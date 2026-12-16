package polynomial

import "testing"

func monicEqualPOF(a, b *PolyOverField) (bool, error) {
	aMonic, _, err := PolyMonic(a)
	if err != nil {
		return false, err
	}
	bMonic, _, err := PolyMonic(b)
	if err != nil {
		return false, err
	}
	return aMonic.Sub(bMonic).IsZero(), nil
}

func TestCzichowskiEliminantMatchesResultant(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(rationalOne)
	den := x.Mul(x).Add(one) // x^2 + 1

	D := CreateBaseDiffOperator("x")
	Dd, err := D.DerivPolyOverField(den)
	if err != nil {
		t.Fatalf("Deriv(den) failed: %v", err)
	}
	z := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("z"), polyOne))
	a := NewPolyOverFieldConst(rationalOne)
	poly := a.Sub(z.Mul(Dd)) // 1 - z*D(den)

	// Existing PRS/resultant path.
	res, err := Resultant(den, poly)
	if err != nil {
		t.Fatalf("Resultant failed: %v", err)
	}
	resZ, err := convertToZPoly(res, "z")
	if err != nil {
		t.Fatalf("convertToZPoly failed: %v", err)
	}

	// Czichowski Grobner-elimination path.
	cz, err := CzichowskiEliminant(den, poly, "x", "z")
	if err != nil {
		t.Fatalf("CzichowskiEliminant failed: %v", err)
	}

	eq, err := monicEqualPOF(resZ, cz)
	if err != nil {
		t.Fatalf("monic comparison failed: %v", err)
	}
	if !eq {
		t.Fatalf("eliminant mismatch:\nresultant=%v\nczichowski=%v", resZ, cz)
	}
}

func TestCzichowskiEliminantMatchesResultant_WithConstantFieldParameter(t *testing.T) {
	x := NewPolyOverFieldVar("x")
	one := NewPolyOverFieldConst(rationalOne)
	alpha := NewRationalFunc(NewPolyVar("alpha"), polyOne)
	alphaX := NewPolyOverFieldMonomial("x", alpha, 1)
	den := x.Mul(x).Add(alphaX).Add(one) // x^2 + alpha*x + 1

	D := CreateBaseDiffOperator("x")
	Dd, err := D.DerivPolyOverField(den)
	if err != nil {
		t.Fatalf("Deriv(den) failed: %v", err)
	}
	z := NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("z"), polyOne))
	a := NewPolyOverFieldConst(rationalOne)
	poly := a.Sub(z.Mul(Dd)) // 1 - z*D(den)

	res, err := Resultant(den, poly)
	if err != nil {
		t.Fatalf("Resultant failed: %v", err)
	}
	resZ, err := convertToZPoly(res, "z")
	if err != nil {
		t.Fatalf("convertToZPoly failed: %v", err)
	}

	cz, err := CzichowskiEliminant(den, poly, "x", "z")
	if err != nil {
		t.Fatalf("CzichowskiEliminant failed: %v", err)
	}

	eq, err := monicEqualPOF(resZ, cz)
	if err != nil {
		t.Fatalf("monic comparison failed: %v", err)
	}
	if !eq {
		t.Fatalf("eliminant mismatch with parameterized constants:\nresultant=%v\nczichowski=%v", resZ, cz)
	}
}

func TestResidueReduce_CzichowskiBackendEquivalentOnRationalCase(t *testing.T) {
	D := CreateBaseDiffOperator("x")
	num := NewPolyOverFieldConst(rationalOne)
	x := NewPolyOverFieldVar("x")
	den := x.Mul(x).Add(NewPolyOverFieldConst(rationalOne)) // x^2 + 1

	defaultLogParts, defaultElem, err := ResidueReduce(num, den, D)
	if err != nil {
		t.Fatalf("default ResidueReduce failed: %v", err)
	}

	t.Setenv("BL_RESIDUE_BACKEND", "czichowski")
	czLogParts, czElem, err := ResidueReduce(num, den, D)
	if err != nil {
		t.Fatalf("Czichowski ResidueReduce failed: %v", err)
	}

	if defaultElem != czElem {
		t.Fatalf("elementarity mismatch: default=%v czichowski=%v", defaultElem, czElem)
	}
	if len(defaultLogParts) != len(czLogParts) {
		t.Fatalf("log-part count mismatch: default=%d czichowski=%d", len(defaultLogParts), len(czLogParts))
	}
	if len(defaultLogParts) == 0 {
		t.Fatalf("expected non-empty log parts for 1/(x^2+1)")
	}

	for i := range defaultLogParts {
		eqCoeff, err := monicEqualPOF(defaultLogParts[i].CoeffPoly, czLogParts[i].CoeffPoly)
		if err != nil {
			t.Fatalf("coeff poly comparison failed at %d: %v", i, err)
		}
		if !eqCoeff {
			t.Fatalf("coeff poly mismatch at %d:\ndefault=%v\nczichowski=%v", i, defaultLogParts[i].CoeffPoly, czLogParts[i].CoeffPoly)
		}
		// The arguments agree up to a constant factor modulo the residue polynomial: Czichowski
		// returns pp_x(P_2), monic in x (Bronstein Thm 2.6.1(i), p.53), while the LRT subresultant
		// need not be monic (here -2zx + 1 = -2z(x + 2z) mod z^2 + 1/4). Constant factors do not
		// change Σ α·log S(α, x) up to a constant (Ferratica-0y53q.4).
		q, _, err := PolyMonic(czLogParts[i].CoeffPoly)
		if err != nil {
			t.Fatal(err)
		}
		zVar := q.Var
		monicModQ := func(arg *PolyOverField) *PolyOverField {
			inv, err := inverseModQ(arg.LeadingCoeff(), q, zVar)
			if err != nil {
				t.Fatalf("leading coefficient of %s not invertible mod %s: %v", arg, q, err)
			}
			r, err := reduceArgPolyModQ(arg.Mul(NewPolyOverFieldConst(inv)), q, zVar)
			if err != nil {
				t.Fatal(err)
			}
			return r
		}
		if !monicModQ(defaultLogParts[i].ArgPoly).Sub(monicModQ(czLogParts[i].ArgPoly)).IsZero() {
			t.Fatalf("arg poly mismatch at %d:\ndefault=%v\nczichowski=%v", i, defaultLogParts[i].ArgPoly, czLogParts[i].ArgPoly)
		}
		if err := verifyResidueLogParts(num, den, D, zVar, czLogParts, nil); err != nil {
			t.Fatalf("Czichowski log part failed exact verification: %v", err)
		}
	}
}

func TestResidueReduce_CzichowskiBackend_AllowsFieldContext(t *testing.T) {
	field := NewDifferentialField("x")
	D := field.DerivOp
	num := NewPolyOverFieldConst(rationalOne)
	x := NewPolyOverFieldVar("x")
	den := x.Mul(x).Add(NewPolyOverFieldConst(rationalOne)) // x^2 + 1

	defaultLogParts, defaultElem, err := ResidueReduceWithField(num, den, D, field)
	if err != nil {
		t.Fatalf("default ResidueReduceWithField failed: %v", err)
	}

	t.Setenv("BL_RESIDUE_BACKEND", "czichowski")
	czLogParts, czElem, err := ResidueReduceWithField(num, den, D, field)
	if err != nil {
		t.Fatalf("Czichowski ResidueReduceWithField failed: %v", err)
	}

	if defaultElem != czElem {
		t.Fatalf("elementarity mismatch: default=%v czichowski=%v", defaultElem, czElem)
	}
	if len(defaultLogParts) != len(czLogParts) {
		t.Fatalf("log-part count mismatch: default=%d czichowski=%d", len(defaultLogParts), len(czLogParts))
	}
}
