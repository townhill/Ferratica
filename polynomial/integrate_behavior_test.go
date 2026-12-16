package polynomial

import (
	"math/big"
	"strings"
	"testing"
)

func TestTryIntegrateXOverQuartic_ScaledEquivalents(t *testing.T) {
	t.Run("exact", func(t *testing.T) {
		num := NewPolyOverFieldVar("x")
		den := NewPolyOverFieldMonomial("x", rationalOne, 4).Add(NewPolyOverFieldConst(rationalOne))

		res := tryIntegrateXOverQuartic(num, den, "x")
		if res == nil || len(res.ArctanParts) != 1 {
			t.Fatalf("expected quartic shortcut result, got %v", res)
		}
		coeff, ok := rationalFuncAsRat(res.ArctanParts[0].Coeff)
		if !ok || coeff.Cmp(big.NewRat(1, 2)) != 0 {
			t.Fatalf("expected coeff 1/2, got %v", res.ArctanParts[0].Coeff)
		}
	})

	t.Run("scaled", func(t *testing.T) {
		two := NewRationalConst(big.NewRat(2, 1))
		num := NewPolyOverFieldMonomial("x", two, 1)
		den := NewPolyOverFieldMonomial("x", two, 4).Add(NewPolyOverFieldConst(two))

		res := tryIntegrateXOverQuartic(num, den, "x")
		if res == nil || len(res.ArctanParts) != 1 {
			t.Fatalf("expected quartic shortcut result, got %v", res)
		}
		coeff, ok := rationalFuncAsRat(res.ArctanParts[0].Coeff)
		if !ok || coeff.Cmp(big.NewRat(1, 2)) != 0 {
			t.Fatalf("expected coeff 1/2, got %v", res.ArctanParts[0].Coeff)
		}
	})
}

func TestUsesMultipleLogExtensions_NestedVsIndependent(t *testing.T) {
	one := NewPolyOverFieldConst(rationalOne)

	t.Run("nested chain allowed", func(t *testing.T) {
		field := NewDifferentialField("x")
		x := NewRationalFunc(NewPolyVar("x"), polyOne)
		if err := field.AddLogExtension(x, "t1"); err != nil {
			t.Fatalf("AddLogExtension(t1) failed: %v", err)
		}
		if err := field.AddLogExtension(NewRationalFunc(NewPolyVar("t1"), polyOne), "t2"); err != nil {
			t.Fatalf("AddLogExtension(t2) failed: %v", err)
		}

		fNum := NewPolyOverFieldVar("t2").Add(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("t1"), polyOne)))
		multi, err := usesMultipleLogExtensions(field, fNum, one)
		if err != nil {
			t.Fatalf("usesMultipleLogExtensions returned error: %v", err)
		}
		if multi {
			t.Fatalf("nested log chain should not trigger multiple-log bailout")
		}
	})

	t.Run("independent logs still blocked", func(t *testing.T) {
		field := NewDifferentialField("x")
		x := NewPolyVar("x")
		xRF := NewRationalFunc(x, polyOne)
		xPlusOneRF := NewRationalFunc(x.Add(NewPolyConst(big.NewRat(1, 1))), polyOne)
		if err := field.AddLogExtension(xRF, "t1"); err != nil {
			t.Fatalf("AddLogExtension(t1) failed: %v", err)
		}
		if err := field.AddLogExtension(xPlusOneRF, "t2"); err != nil {
			t.Fatalf("AddLogExtension(t2) failed: %v", err)
		}

		fNum := NewPolyOverFieldVar("t2").Add(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("t1"), polyOne)))
		multi, err := usesMultipleLogExtensions(field, fNum, one)
		if err != nil {
			t.Fatalf("usesMultipleLogExtensions returned error: %v", err)
		}
		if !multi {
			t.Fatalf("independent logs should still trigger multiple-log bailout")
		}
	})

	t.Run("dependent logs by structure theorem are allowed", func(t *testing.T) {
		field := NewDifferentialField("x")
		x := NewPolyVar("x")
		xRF := NewRationalFunc(x, polyOne)
		if err := field.AddLogExtension(xRF, "t1"); err != nil {
			t.Fatalf("AddLogExtension(t1) failed: %v", err)
		}

		// t2 = log(x^2) is dependent on t1 via log(x^2)=2*log(x)+const.
		// Add it manually to simulate a pre-existing non-normalized tower.
		x2RF := NewRationalFunc(x.Mul(x), polyOne)
		Dx2 := field.DerivOp.DerivRationalFunc(x2RF)
		field.Extensions = append(field.Extensions, &Extension{
			Var:     "t2",
			Type:    ExtensionLog,
			Operand: x2RF,
			Deriv:   Dx2.Div(x2RF).Simplify(),
		})
		field.DerivOp.VarDeriv["t2"] = Dx2.Div(x2RF).Simplify()

		// t1 sits in the coefficient field, as in the neighbouring subtest: adding the two bare
		// generators t2 + t1 as PolyOverField values is two polynomials in different variables,
		// which PolyOverField refuses (resolveFieldVar) and which used to collapse to 2*t2, so the
		// integrand never depended on t1 and the structure-theorem check was never exercised
		// (Ferratica-suq03).
		fNum := NewPolyOverFieldVar("t2").Add(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("t1"), polyOne)))
		if !polyOverFieldDependsOnVar(fNum, "t1") || !polyOverFieldDependsOnVar(fNum, "t2") {
			t.Fatalf("test setup error: fNum must depend on both t1 and t2")
		}
		multi, err := usesMultipleLogExtensions(field, fNum, one)
		if err != nil {
			t.Fatalf("usesMultipleLogExtensions returned error: %v", err)
		}
		if multi {
			t.Fatalf("structure-dependent logs should not trigger multiple-log bailout")
		}
	})
}

func TestUsesMultipleLogExtensions_CheckErrorPropagatesAsError(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewRationalFunc(NewPolyVar("x"), polyOne)
	if err := field.AddLogExtension(x, "t1"); err != nil {
		t.Fatalf("AddLogExtension(t1) failed: %v", err)
	}

	// Inject malformed second log extension: nil operand causes CheckLogDependency
	// to fail if this extension participates in the integrand.
	field.Extensions = append(field.Extensions, &Extension{
		Var:     "t2",
		Type:    ExtensionLog,
		Operand: nil,
		Deriv:   rationalOne,
	})
	field.DerivOp.VarDeriv["t2"] = rationalOne

	one := NewPolyOverFieldConst(rationalOne)
	fNum := NewPolyOverFieldVar("t2").Add(NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("t1"), polyOne)))
	if !polyOverFieldDependsOnVar(fNum, "t1") || !polyOverFieldDependsOnVar(fNum, "t2") {
		t.Fatalf("test setup error: fNum must depend on both t1 and t2")
	}

	multi, err := usesMultipleLogExtensions(field, fNum, one)
	if err == nil {
		t.Fatalf("expected dependency-check error, got nil")
	}
	if multi {
		t.Fatalf("error path must not classify as multi-log/non-elementary")
	}

	res, integErr := Integrate(fNum, one, field)
	if integErr == nil {
		t.Fatalf("expected Integrate to return explicit dependency-check error")
	}
	if res != nil {
		t.Fatalf("expected nil result on dependency-check failure, got %#v", res)
	}
	if !strings.Contains(integErr.Error(), "unable to decide logarithmic dependency structure") {
		t.Fatalf("unexpected Integrate error: %v", integErr)
	}
}
