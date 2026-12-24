package polynomial

import (
	"ferratica/parser"
	"math/big"
	"testing"
	"time"
)

func TestRepeatedPartAndRadical_MultiplicityExtraction(t *testing.T) {
	x := NewPolyVar("x")
	p := polyMVPow(x, 2).Mul(polyMVPow(x.Add(polyOne), 3))

	repeated, radical, ok := repeatedPartAndRadical(p)
	if !ok {
		t.Fatalf("repeatedPartAndRadical returned ok=false")
	}

	wantRepeated := x.Mul(polyMVPow(x.Add(polyOne), 2))
	wantRadical := x.Mul(x.Add(polyOne))

	if repeated.Sub(wantRepeated).IsZero() == false {
		t.Fatalf("unexpected repeated part: got=%s want=%s", repeated, wantRepeated)
	}
	if radical.Sub(wantRadical).IsZero() == false {
		t.Fatalf("unexpected radical part: got=%s want=%s", radical, wantRadical)
	}
}

func TestSplitSquarefreeFactorMV_BronsteinExample1012Content(t *testing.T) {
	field := NewDifferentialField("x")
	if err := field.AddExpExtension(NewRationalFunc(NewPolyVar("x"), polyOne), "y"); err != nil {
		t.Fatalf("AddExpExtension(y) failed: %v", err)
	}

	x := NewPolyVar("x")
	y := NewPolyVar("y")
	p := x.Mul(y).Add(polyMVPow(x, 2).Mul(polyMVPow(y, 2)))

	normal, special, ok := splitSquarefreeFactorMV(p, field, denDK(field))
	if !ok {
		t.Fatalf("splitSquarefreeFactorMV returned ok=false")
	}
	if len(normal) != 1 || len(special) != 1 {
		t.Fatalf("expected one squarefree level, got normal=%d special=%d", len(normal), len(special))
	}

	wantNormal := x.Add(polyMVPow(x, 2).Mul(y))
	if !normal[0].Sub(wantNormal).IsZero() {
		t.Fatalf("normal factor mismatch: got=%s want=%s", normal[0], wantNormal)
	}
	if !special[0].Sub(y).IsZero() {
		t.Fatalf("special factor mismatch: got=%s want=%s", special[0], y)
	}
}

func TestSplitSquarefreeNormalDataMV_RepeatedNormalFactors(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	p := polyMVPow(x, 2).Mul(polyMVPow(x.Add(polyOne), 3))

	denExtra, radical, specials, ok := splitSquarefreeNormalDataMV(p, field, denDK(field))
	if !ok {
		t.Fatalf("splitSquarefreeNormalDataMV returned ok=false")
	}
	wantExtra := x.Mul(polyMVPow(x.Add(polyOne), 2))
	wantRadical := x.Mul(x.Add(polyOne))
	if !denExtra.Sub(wantExtra).IsZero() {
		t.Fatalf("denominator correction mismatch: got=%s want=%s", denExtra, wantExtra)
	}
	if !radical.Sub(wantRadical).IsZero() {
		t.Fatalf("radical mismatch: got=%s want=%s", radical, wantRadical)
	}
	if len(specials) != 0 {
		t.Fatalf("expected no special factors, got %d", len(specials))
	}
}

func TestFactorCandidatesMV_UsesExactBivariateFactorization(t *testing.T) {
	field := NewDifferentialField("x")
	field.Extensions = append(field.Extensions, &Extension{
		Var:   "t",
		Type:  ExtensionPrimitive,
		Deriv: NewRationalFunc(NewPolyVar("x"), polyOne),
	})
	field.DerivOp.VarDeriv["t"] = NewRationalFunc(NewPolyVar("x"), polyOne)

	x := NewPolyVar("x")
	tv := NewPolyVar("t")
	p := x.Add(polyOne).Mul(tv.Add(polyOne))

	candidates := factorCandidatesMV(p, field)
	hasXPlusOne := false
	hasTPlusOne := false
	for _, c := range candidates {
		if c == nil {
			continue
		}
		if c.Sub(x.Add(polyOne)).IsZero() {
			hasXPlusOne = true
		}
		if c.Sub(tv.Add(polyOne)).IsZero() {
			hasTPlusOne = true
		}
	}
	if !hasXPlusOne || !hasTPlusOne {
		t.Fatalf("expected bivariate factors x+1 and t+1, got %v", candidates)
	}
}

func TestParallelRischPhase4_BivariateNormalFactorLogsUseSeparateCoefficients(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	tv := NewPolyVar("t")
	dt := NewRationalFunc(x, polyOne)
	field.Extensions = append(field.Extensions, &Extension{
		Var:   "t",
		Type:  ExtensionPrimitive,
		Deriv: dt,
	})
	field.DerivOp.VarDeriv["t"] = dt

	// f = D(log(x+1) + 2*log(t+1)).
	f := NewRationalFunc(polyOne, x.Add(polyOne)).
		Add(NewRationalFunc(NewPolyConst(big.NewRat(2, 1)).Mul(x), tv.Add(polyOne))).
		Simplify()

	anti, logTerms, ok := tryParallelIntegratePhase4(f, field, time.Time{})
	if !ok {
		t.Fatalf("tryParallelIntegratePhase4: expected success for separated bivariate normal factors")
	}

	hasXPlusOne := false
	hasTPlusOne := false
	for _, term := range logTerms {
		if term.Arg == nil || parallelCoeffIsZero(term.Coeff, field) {
			continue
		}
		if term.Arg.Sub(x.Add(polyOne)).IsZero() {
			hasXPlusOne = true
			if !parallelCoeffEqualsRat(term.Coeff, big.NewRat(1, 1)) {
				t.Fatalf("expected coefficient 1 for log(x+1), got %s", term.Coeff)
			}
		}
		if term.Arg.Sub(tv.Add(polyOne)).IsZero() {
			hasTPlusOne = true
			if !parallelCoeffEqualsRat(term.Coeff, big.NewRat(2, 1)) {
				t.Fatalf("expected coefficient 2 for log(t+1), got %s", term.Coeff)
			}
		}
	}
	if !hasXPlusOne || !hasTPlusOne {
		t.Fatalf("expected separate log terms for x+1 and t+1, got %+v", logTerms)
	}

	got := field.DerivOp.DerivRationalFunc(anti).Simplify()
	for _, term := range logTerms {
		if term.Arg == nil || parallelCoeffIsZero(term.Coeff, field) {
			continue
		}
		Dq := field.DerivOp.DerivPolyMV(term.Arg)
		if Dq == nil || Dq.IsZero() {
			continue
		}
		got = got.Add(Dq.Div(NewRationalFunc(term.Arg, polyOne)).Mul(term.Coeff)).Simplify()
	}
	if !IsZeroInField(got.Sub(f), field) {
		t.Fatalf("verification failed: D(anti)+logparts != f (anti=%s, f=%s)", anti, f)
	}
}

func TestParallelRischPhase4_AlgebraicClosureQuadraticNormalFactors(t *testing.T) {
	for _, radicand := range []int64{2, 3} {
		t.Run(NewPolyConst(big.NewRat(radicand, 1)).String(), func(t *testing.T) {
			field := NewDifferentialField("x")
			x := NewPolyVar("x")
			den := polyMVPow(x, 2).Sub(NewPolyConst(big.NewRat(radicand, 1)))
			f := NewRationalFunc(polyOne, den)

			anti, logTerms, ok := tryParallelIntegratePhase4(f, field, time.Time{})
			if !ok {
				t.Fatalf("tryParallelIntegratePhase4: expected algebraic-closure log solution for %s", f)
			}
			if !field.HasAlgebraicConstants() {
				t.Fatalf("expected Phase 4 to adjoin a constant-field square root")
			}

			nonzeroLogs := 0
			got := field.DerivOp.DerivRationalFunc(anti).Simplify()
			for _, term := range logTerms {
				if term.Arg == nil || parallelCoeffIsZero(term.Coeff, field) {
					continue
				}
				nonzeroLogs++
				Dq := field.DerivOp.DerivPolyMV(term.Arg)
				if Dq == nil || Dq.IsZero() {
					continue
				}
				got = got.Add(Dq.Div(NewRationalFunc(term.Arg, polyOne)).Mul(term.Coeff)).Simplify()
			}
			if nonzeroLogs < 2 {
				t.Fatalf("expected two algebraic log factors, got %+v", logTerms)
			}
			if !IsZeroInField(got.Sub(f), field) {
				t.Fatalf("verification failed: got=%s want=%s anti=%s logs=%+v", got, f, anti, logTerms)
			}
		})
	}
}

func TestFactorCandidatesAlgebraicClosureMV_BinaryQuadraticFormSplits(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	p := polyMVPow(x, 2).Add(polyMVPow(y, 2))

	candidates := factorCandidatesAlgebraicClosureMV(p, field)
	if len(candidates) != 2 {
		t.Fatalf("expected two algebraic binary-form factors, got %v", candidates)
	}
	if field.GetAlgebraicConstant("alpha_sqrt_m4") == nil {
		t.Fatalf("expected x^2+y^2 split to adjoin sqrt(-4), got %+v", field.ConstField)
	}
	product := polyOne
	for _, q := range candidates {
		if q == nil || polyMVDegreeInVar(q, "x") != 1 || polyMVDegreeInVar(q, "y") != 1 {
			t.Fatalf("expected bilinear factor in x and y, got %s", q)
		}
		product = product.Mul(q)
	}
	if !IsZeroInField(NewRationalFunc(product.Sub(p), polyOne), field) {
		scaled := p.Mul(NewPolyConst(big.NewRat(4, 1)))
		if !IsZeroInField(NewRationalFunc(product.Sub(scaled), polyOne), field) {
			t.Fatalf("split factors do not multiply back to %s up to constant scale: %v", p, candidates)
		}
	}
}

func TestParallelRischPhase4_AlgebraicClosureBinaryQuadraticNormalFactors(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	y := NewPolyVar("y")

	den := polyMVPow(x, 2).Add(polyMVPow(y, 2))
	f := NewRationalFunc(polyOne, den)
	anti, logTerms, ok := tryParallelIntegratePhase4(f, field, time.Time{})
	if !ok {
		t.Fatalf("tryParallelIntegratePhase4: expected algebraic-closure log solution for %s", f)
	}
	if field.GetAlgebraicConstant("alpha_sqrt_m4") == nil {
		t.Fatalf("expected Phase 4 to adjoin sqrt(-4), got %+v", field.ConstField)
	}

	nonzeroLogs := 0
	got := field.DerivOp.DerivRationalFunc(anti).Simplify()
	for _, term := range logTerms {
		if term.Arg == nil || parallelCoeffIsZero(term.Coeff, field) {
			continue
		}
		nonzeroLogs++
		Dq := field.DerivOp.DerivPolyMV(term.Arg)
		if Dq == nil || Dq.IsZero() {
			continue
		}
		got = got.Add(Dq.Div(NewRationalFunc(term.Arg, polyOne)).Mul(term.Coeff)).Simplify()
	}
	if nonzeroLogs < 2 {
		t.Fatalf("expected two algebraic log factors, got %+v", logTerms)
	}
	if !IsZeroInField(got.Sub(f), field) {
		t.Fatalf("verification failed: got=%s want=%s anti=%s logs=%+v", got, f, anti, logTerms)
	}
}

func TestFactorCandidatesAlgebraicClosureMV_QuadraticWithPolynomialSquareDiscriminant(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	yPlusOne := y.Add(polyOne)
	p := polyMVPow(x, 2).Add(polyMVPow(yPlusOne, 2))

	candidates := factorCandidatesAlgebraicClosureMV(p, field)
	if len(candidates) != 2 {
		t.Fatalf("expected two algebraic quadratic-in-x factors, got %v", candidates)
	}
	if field.GetAlgebraicConstant("alpha_sqrt_m4") == nil {
		t.Fatalf("expected split to adjoin sqrt(-4), got %+v", field.ConstField)
	}
	product := polyOne
	for _, q := range candidates {
		if q == nil || polyMVDegreeInVar(q, "x") != 1 || polyMVDegreeInVar(q, "y") != 1 {
			t.Fatalf("expected factor linear in x and y, got %s", q)
		}
		product = product.Mul(q)
	}
	scaled := p.Mul(NewPolyConst(big.NewRat(4, 1)))
	if !IsZeroInField(NewRationalFunc(product.Sub(scaled), polyOne), field) {
		t.Fatalf("split factors do not multiply back to %s up to constant scale: %v", p, candidates)
	}
}

func TestFactorCandidatesAlgebraicClosureMV_PowerQuadraticCompression(t *testing.T) {
	field := NewDifferentialField("y")
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	xPlusOne := x.Add(polyOne)
	p := polyMVPow(y, 4).Add(polyMVPow(xPlusOne, 2))

	candidates := factorCandidatesAlgebraicClosureMV(p, field)
	if len(candidates) != 2 {
		t.Fatalf("expected two compressed algebraic factors, got %v", candidates)
	}
	if field.GetAlgebraicConstant("alpha_sqrt_m4") == nil {
		t.Fatalf("expected compressed split to adjoin sqrt(-4), got %+v", field.ConstField)
	}
	product := polyOne
	for _, q := range candidates {
		if q == nil || polyMVDegreeInVar(q, "y") != 2 || polyMVDegreeInVar(q, "x") != 1 {
			t.Fatalf("expected factor quadratic in y and linear in x, got %s", q)
		}
		product = product.Mul(q)
	}
	scaled := p.Mul(NewPolyConst(big.NewRat(4, 1)))
	if !IsZeroInField(NewRationalFunc(product.Sub(scaled), polyOne), field) {
		t.Fatalf("compressed split factors do not multiply back to %s up to constant scale: %v", p, candidates)
	}
}

func TestFactorCandidatesAlgebraicClosureMV_UnivariateRationalFactorsSplitAbsolutely(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	p := polyMVPow(x, 3).Add(polyOne)

	candidates := factorCandidatesAlgebraicClosureMV(p, field)
	if len(candidates) != 3 {
		t.Fatalf("expected three absolute factors for x^3+1, got %v", candidates)
	}
	if field.GetAlgebraicConstant("alpha_sqrt_m3") == nil {
		t.Fatalf("expected quadratic cofactor split to adjoin sqrt(-3), got %+v", field.ConstField)
	}
	product := polyOne
	for _, q := range candidates {
		if q == nil || polyMVDegreeInVar(q, "x") != 1 {
			t.Fatalf("expected linear factor in x, got %s", q)
		}
		product = product.Mul(q)
	}
	scale, ok := rationalScaleBetweenPolysModuloField(product, p, field)
	if !ok || scale == nil || scale.Sign() == 0 {
		t.Fatalf("absolute factors do not multiply back to %s up to scalar: %v", p, candidates)
	}
	if !IsZeroInField(NewRationalFunc(product.Sub(p.Mul(NewPolyConst(scale))), polyOne), field) {
		t.Fatalf("absolute factors fail scaled product verification for %s: %v", p, candidates)
	}
}

func TestFactorCandidatesAlgebraicClosureMV_BinaryCubicPowerFormSplits(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	p := polyMVPow(x, 3).Add(polyMVPow(y, 3))

	candidates := factorCandidatesAlgebraicClosureMV(p, field)
	if len(candidates) != 3 {
		t.Fatalf("expected three absolute binary-cubic factors, got %v", candidates)
	}
	if field.GetAlgebraicConstant("alpha_sqrt_m3") == nil {
		t.Fatalf("expected cubic power split to adjoin sqrt(-3), got %+v", field.ConstField)
	}
	product := polyOne
	for _, q := range candidates {
		if q == nil || polyMVDegreeInVar(q, "x") != 1 || polyMVDegreeInVar(q, "y") != 1 {
			t.Fatalf("expected factor linear in x and y, got %s", q)
		}
		product = product.Mul(q)
	}
	scale, ok := rationalScaleBetweenPolysModuloField(product, p, field)
	if !ok || scale == nil || scale.Sign() == 0 {
		t.Fatalf("binary cubic factors do not multiply back to %s up to scalar: %v", p, candidates)
	}
	if !IsZeroInField(NewRationalFunc(product.Sub(p.Mul(NewPolyConst(scale))), polyOne), field) {
		t.Fatalf("binary cubic factors fail scaled product verification for %s: %v", p, candidates)
	}
}

func TestFactorCandidatesAlgebraicClosureMV_BinaryHomogeneousQuarticSplits(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	p := polyMVPow(x, 4).Add(polyMVPow(x, 2).Mul(polyMVPow(y, 2))).Add(polyMVPow(y, 4))

	candidates := factorCandidatesAlgebraicClosureMV(p, field)
	if len(candidates) != 4 {
		t.Fatalf("expected four absolute factors for binary homogeneous quartic, got %v", candidates)
	}
	if field.GetAlgebraicConstant("alpha_sqrt_m3") == nil {
		t.Fatalf("expected quartic split to adjoin sqrt(-3), got %+v", field.ConstField)
	}
	product := polyOne
	for _, q := range candidates {
		if q == nil || polyMVDegreeInVar(q, "x") != 1 || polyMVDegreeInVar(q, "y") != 1 {
			t.Fatalf("expected factor linear in x and y, got %s", q)
		}
		product = product.Mul(q)
	}
	scale, ok := rationalScaleBetweenPolysModuloField(product, p, field)
	if !ok || scale == nil || scale.Sign() == 0 {
		t.Fatalf("homogeneous quartic factors do not multiply back to %s up to scalar: %v", p, candidates)
	}
	if !IsZeroInField(NewRationalFunc(product.Sub(p.Mul(NewPolyConst(scale))), polyOne), field) {
		t.Fatalf("homogeneous quartic factors fail scaled product verification for %s: %v", p, candidates)
	}
}

func TestParallelRischPhase4_AlgebraicClosureBinaryCubicPowerForm(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	den := polyMVPow(x, 3).Add(polyMVPow(y, 3))
	f := NewRationalFunc(polyOne, den)

	anti, logTerms, ok := tryParallelIntegratePhase4(f, field, time.Time{})
	if !ok {
		t.Fatalf("tryParallelIntegratePhase4: expected algebraic-closure log solution for %s", f)
	}
	if field.GetAlgebraicConstant("alpha_sqrt_m3") == nil {
		t.Fatalf("expected Phase 4 to adjoin sqrt(-3), got %+v", field.ConstField)
	}

	nonzeroLogs := 0
	got := field.DerivOp.DerivRationalFunc(anti).Simplify()
	for _, term := range logTerms {
		if term.Arg == nil || parallelCoeffIsZero(term.Coeff, field) {
			continue
		}
		nonzeroLogs++
		Dq := field.DerivOp.DerivPolyMV(term.Arg)
		if Dq == nil || Dq.IsZero() {
			continue
		}
		got = got.Add(Dq.Div(NewRationalFunc(term.Arg, polyOne)).Mul(term.Coeff)).Simplify()
	}
	if nonzeroLogs < 3 {
		t.Fatalf("expected three algebraic log factors, got %+v", logTerms)
	}
	if !IsZeroInField(got.Sub(f), field) {
		t.Fatalf("verification failed: got=%s want=%s anti=%s logs=%+v", got, f, anti, logTerms)
	}
}

func TestParallelRischPhase4_AlgebraicClosureQuadraticPolynomialDiscriminant(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	yPlusOne := y.Add(polyOne)
	den := polyMVPow(x, 2).Add(polyMVPow(yPlusOne, 2))
	f := NewRationalFunc(polyOne, den)

	anti, logTerms, ok := tryParallelIntegratePhase4(f, field, time.Time{})
	if !ok {
		t.Fatalf("tryParallelIntegratePhase4: expected algebraic-closure log solution for %s", f)
	}
	if field.GetAlgebraicConstant("alpha_sqrt_m4") == nil {
		t.Fatalf("expected Phase 4 to adjoin sqrt(-4), got %+v", field.ConstField)
	}

	nonzeroLogs := 0
	got := field.DerivOp.DerivRationalFunc(anti).Simplify()
	for _, term := range logTerms {
		if term.Arg == nil || parallelCoeffIsZero(term.Coeff, field) {
			continue
		}
		nonzeroLogs++
		Dq := field.DerivOp.DerivPolyMV(term.Arg)
		if Dq == nil || Dq.IsZero() {
			continue
		}
		got = got.Add(Dq.Div(NewRationalFunc(term.Arg, polyOne)).Mul(term.Coeff)).Simplify()
	}
	if nonzeroLogs < 2 {
		t.Fatalf("expected two algebraic log factors, got %+v", logTerms)
	}
	if !IsZeroInField(got.Sub(f), field) {
		t.Fatalf("verification failed: got=%s want=%s anti=%s logs=%+v", got, f, anti, logTerms)
	}
}

func TestParallelRischPhase4_AlgebraicClosureCubicBinomialNormalFactors(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	den := polyMVPow(x, 3).Sub(NewPolyConst(big.NewRat(2, 1)))
	f := NewRationalFunc(polyOne, den)

	anti, logTerms, ok := tryParallelIntegratePhase4(f, field, time.Time{})
	if !ok {
		t.Fatalf("tryParallelIntegratePhase4: expected algebraic-closure log solution for %s", f)
	}
	if !field.HasAlgebraicConstants() || field.GetAlgebraicConstant("zeta3") == nil {
		t.Fatalf("expected Phase 4 to adjoin cubic root and zeta3 constants")
	}

	nonzeroLogs := 0
	got := field.DerivOp.DerivRationalFunc(anti).Simplify()
	for _, term := range logTerms {
		if term.Arg == nil || parallelCoeffIsZero(term.Coeff, field) {
			continue
		}
		nonzeroLogs++
		Dq := field.DerivOp.DerivPolyMV(term.Arg)
		if Dq == nil || Dq.IsZero() {
			continue
		}
		got = got.Add(Dq.Div(NewRationalFunc(term.Arg, polyOne)).Mul(term.Coeff)).Simplify()
	}
	if nonzeroLogs < 3 {
		t.Fatalf("expected cubic splitting to provide at least three non-zero algebraic logs, got %+v", logTerms)
	}
	if !IsZeroInField(got.Sub(f), field) {
		t.Fatalf("verification failed: got=%s want=%s anti=%s logs=%+v", got, f, anti, logTerms)
	}
}

func TestFactorCandidatesAlgebraicClosureMV_GeneralIrreducibleCubicSplits(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	p := polyMVPow(x, 3).Add(x).Add(polyOne)

	candidates := factorCandidatesAlgebraicClosureMV(p, field)
	if len(candidates) != 3 {
		t.Fatalf("expected three algebraic split factors for %s, got %v", p, candidates)
	}
	if field.GetAlgebraicConstant("alpha_split_1") == nil || field.GetAlgebraicConstant("alpha_split_2") == nil {
		t.Fatalf("expected generated splitting constants, got %+v", field.ConstField)
	}
	product := polyOne
	for _, q := range candidates {
		if q == nil || polyMVDegreeInVar(q, "x") != 1 {
			t.Fatalf("expected linear factor in x, got %s", q)
		}
		product = product.Mul(q)
	}
	if !IsZeroInField(NewRationalFunc(product.Sub(p), polyOne), field) {
		t.Fatalf("split factors do not multiply back to %s modulo generated field: %v", p, candidates)
	}
}

func TestParallelRischPhase4_AlgebraicClosureGeneralCubicNormalFactors(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	den := polyMVPow(x, 3).Add(x).Add(polyOne)
	f := NewRationalFunc(polyOne, den)

	anti, logTerms, ok := tryParallelIntegratePhase4(f, field, time.Time{})
	if !ok {
		t.Fatalf("tryParallelIntegratePhase4: expected generated splitting-field log solution for %s", f)
	}
	if field.GetAlgebraicConstant("alpha_split_1") == nil || field.GetAlgebraicConstant("alpha_split_2") == nil {
		t.Fatalf("expected generated splitting constants, got %+v", field.ConstField)
	}

	nonzeroLogs := 0
	got := field.DerivOp.DerivRationalFunc(anti).Simplify()
	for _, term := range logTerms {
		if term.Arg == nil || parallelCoeffIsZero(term.Coeff, field) {
			continue
		}
		nonzeroLogs++
		Dq := field.DerivOp.DerivPolyMV(term.Arg)
		if Dq == nil || Dq.IsZero() {
			continue
		}
		got = got.Add(Dq.Div(NewRationalFunc(term.Arg, polyOne)).Mul(term.Coeff)).Simplify()
	}
	if nonzeroLogs < 3 {
		t.Fatalf("expected three generated algebraic log factors, got %+v", logTerms)
	}
	if !IsZeroInField(got.Sub(f), field) {
		t.Fatalf("verification failed: got=%s want=%s anti=%s logs=%+v", got, f, anti, logTerms)
	}
}

func TestFactorCandidatesAlgebraicClosureMV_QuarticBinomialSplitsWithI(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	p := polyMVPow(x, 4).Sub(NewPolyConst(big.NewRat(2, 1)))

	candidates := factorCandidatesAlgebraicClosureMV(p, field)
	if len(candidates) < 4 {
		t.Fatalf("expected four algebraic quartic root factors, got %v", candidates)
	}
	if field.GetAlgebraicConstant("i_const") == nil {
		t.Fatalf("expected quartic binomial split to adjoin i_const")
	}
	for _, q := range candidates {
		if q == nil || polyMVDegreeInVar(q, "x") != 1 {
			t.Fatalf("expected linear factor in x, got %s", q)
		}
	}
}

func TestFactorCandidatesAlgebraicClosureMV_RationalSubfactorSplitsAbsolutely(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	p := y.Add(polyOne).Mul(polyMVPow(x, 2).Add(polyOne))

	candidates := factorCandidatesAlgebraicClosureMV(p, field)
	if len(candidates) != 3 {
		t.Fatalf("expected rational factor plus the absolute split of x^2+1, got %v", candidates)
	}
	if !field.HasAlgebraicConstants() {
		t.Fatalf("expected generated sqrt(-1) constant")
	}
	hasYPlusOne := false
	product := polyOne
	for _, q := range candidates {
		if q == nil {
			t.Fatalf("unexpected nil factor in %v", candidates)
		}
		if q.Sub(y.Add(polyOne)).IsZero() {
			hasYPlusOne = true
			continue
		}
		if polyMVDegreeInVar(q, "x") != 1 {
			t.Fatalf("expected linear algebraic factors in x or y+1, got %s", q)
		}
		product = product.Mul(q)
	}
	if !hasYPlusOne {
		t.Fatalf("expected rational factor y+1 to be preserved, got %v", candidates)
	}
	target := polyMVPow(x, 2).Add(polyOne)
	scale, ok := rationalScaleBetweenPolysModuloField(product, target, field)
	if !ok || scale == nil || scale.Sign() == 0 {
		t.Fatalf("subfactor split product mismatch: product=%s candidates=%v", product, candidates)
	}
	if !IsZeroInField(NewRationalFunc(product.Sub(target.Mul(NewPolyConst(scale))), polyOne), field) {
		t.Fatalf("subfactor split product mismatch: product=%s candidates=%v", product, candidates)
	}
}

func TestIsSimpleSquarefreePrimitiveTower(t *testing.T) {
	field := NewDifferentialField("x")
	if err := field.AddPrimitiveExtension(NewRationalFunc(polyOne, NewPolyVar("x")), "t1"); err != nil {
		t.Fatalf("AddPrimitiveExtension(t1) failed: %v", err)
	}
	if err := field.AddPrimitiveExtension(NewRationalFunc(polyOne, NewPolyVar("x").Add(polyOne)), "t2"); err != nil {
		t.Fatalf("AddPrimitiveExtension(t2) failed: %v", err)
	}
	h := denDK(field)
	if h == nil || h.IsZero() {
		t.Fatalf("unexpected zero den_D(K)")
	}
	if !isSimpleSquarefreePrimitiveTower(field, h) {
		t.Fatalf("expected primitive tower with squarefree den_D(K) to be simple")
	}

	nonSquarefree := NewDifferentialField("x")
	if err := nonSquarefree.AddPrimitiveExtension(NewRationalFunc(polyOne, polyMVPow(NewPolyVar("x"), 2)), "t1"); err != nil {
		t.Fatalf("AddPrimitiveExtension(nonSquarefree) failed: %v", err)
	}
	h2 := denDK(nonSquarefree)
	if h2 == nil || h2.IsZero() {
		t.Fatalf("unexpected zero den_D(K) for nonSquarefree field")
	}
	if isSimpleSquarefreePrimitiveTower(nonSquarefree, h2) {
		t.Fatalf("expected non-squarefree den_D(K) field to be rejected")
	}
}

func TestIsSimpleSquarefreeCh10Field_AiryRiccatiNoSpecialExample(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	tv := NewPolyVar("t")
	dt := NewRationalFunc(x.Sub(polyMVPow(tv, 2)), polyOne)
	field.Extensions = append(field.Extensions, &Extension{
		Var:   "t",
		Type:  ExtensionPrimitive,
		Deriv: dt,
	})
	field.DerivOp.VarDeriv["t"] = dt

	h := denDK(field)
	if h == nil || h.IsZero() {
		t.Fatalf("unexpected zero den_D(K)")
	}
	if !h.IsOne() {
		t.Fatalf("expected den_D(K)=1 for Airy-Riccati source example, got %s", h)
	}
	if isSimpleSquarefreePrimitiveTower(field, h) {
		t.Fatalf("Airy-Riccati field must not be classified by the primitive-only theorem")
	}
	if !isSimpleSquarefreeCh10Field(field, h) {
		t.Fatalf("expected Ch.10 simple-field recognizer to accept the Airy-Riccati no-special source class")
	}
	if specials := findSpecialsMV(field, h, nil); len(specials) != 0 {
		t.Fatalf("expected no detected low-degree specials for Airy-Riccati source class, got %v", specials)
	}
}

func TestParallelRischPhase4_AiryRiccatiSimpleFieldVerified(t *testing.T) {
	field := NewDifferentialField("x")
	x := NewPolyVar("x")
	tv := NewPolyVar("t")
	dt := NewRationalFunc(x.Sub(polyMVPow(tv, 2)), polyOne)
	field.Extensions = append(field.Extensions, &Extension{
		Var:   "t",
		Type:  ExtensionPrimitive,
		Deriv: dt,
	})
	field.DerivOp.VarDeriv["t"] = dt

	target := NewRationalFunc(polyOne, tv.Add(polyOne))
	f := field.DerivOp.DerivRationalFunc(target).Simplify()
	anti, logTerms, ok := tryParallelIntegratePhase4(f, field, time.Time{})
	if !ok {
		t.Fatalf("tryParallelIntegratePhase4: expected verified solution for Airy-Riccati simple-field derivative")
	}

	got := field.DerivOp.DerivRationalFunc(anti).Simplify()
	for _, term := range logTerms {
		if term.Arg == nil || parallelCoeffIsZero(term.Coeff, field) {
			continue
		}
		Dq := field.DerivOp.DerivPolyMV(term.Arg)
		if Dq == nil || Dq.IsZero() {
			continue
		}
		got = got.Add(Dq.Div(NewRationalFunc(term.Arg, polyOne)).Mul(term.Coeff)).Simplify()
	}
	if !IsZeroInField(got.Sub(f), field) {
		t.Fatalf("verification failed: got=%s want=%s anti=%s logs=%+v", got, f, anti, logTerms)
	}
}

func TestParallelRischPhase4_SimpleField_LogTowerShape(t *testing.T) {
	parsed, errs := parser.Parse("1/(x*(1+log(x)))")
	if len(errs) > 0 {
		t.Fatalf("parse error: %s", errs[0].Message)
	}

	builder := NewFieldBuilder("x")
	rf, err := builder.BuildNormalized(parsed)
	if err != nil {
		t.Fatalf("BuildNormalized error: %v", err)
	}

	h := denDK(builder.Field)
	if h == nil || h.IsZero() {
		t.Fatalf("unexpected zero den_D(K)")
	}
	if !isSimpleSquarefreePrimitiveTower(builder.Field, h) {
		t.Fatalf("expected simple squarefree primitive tower for log(x) integrand")
	}

	anti, logTerms, ok := tryParallelIntegratePhase4(rf, builder.Field, time.Time{})
	if !ok {
		t.Fatalf("tryParallelIntegratePhase4: expected success for simple-field log-tower shape")
	}

	got := builder.Field.DerivOp.DerivRationalFunc(anti).Simplify()
	for _, term := range logTerms {
		if term.Arg == nil || parallelCoeffIsZero(term.Coeff, builder.Field) {
			continue
		}
		Dq := builder.Field.DerivOp.DerivPolyMV(term.Arg)
		if Dq == nil || Dq.IsZero() {
			continue
		}
		got = got.Add(Dq.Div(NewRationalFunc(term.Arg, polyOne)).Mul(term.Coeff)).Simplify()
	}
	if !IsZeroInField(got.Sub(rf), builder.Field) {
		t.Fatalf("verification failed: D(anti)+logparts != f (anti=%s, f=%s)", anti, rf)
	}
}
