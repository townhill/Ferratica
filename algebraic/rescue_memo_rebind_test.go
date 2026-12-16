package algebraic

import (
	"fmt"
	"math/big"
	"reflect"
	"testing"
	"time"

	"ferratica/polynomial"
)

// Tests for the key and re-binding of the process-global log-part rescue memos
// (Ferratica-of4t, algebraic/rescue_memo_rebind.go): soleOrbitRescueCache and
// multiOrbitRebuildCache re-bind on a hit, mixedOrbitRescueCache stays pointer-keyed, and all three
// carry the constant field in the key.
//
// The failure these guard: the memos hold LogTerms whose *AlgebraicFunction values are bound to ONE
// *AlgebraicExtension, AlgebraicFunction.Add compares extensions by pointer, and the pipeline
// re-enters IntegrateLogPart with a freshly built extension that prints identically.

func resetRescueMemosForTest(t *testing.T) {
	t.Helper()
	soleOrbitRescueCache.mu.Lock()
	soleOrbitRescueCache.m = map[string]soleOrbitRescueEntry{}
	soleOrbitRescueCache.mu.Unlock()
	multiOrbitRebuildCache.mu.Lock()
	multiOrbitRebuildCache.m = map[string]multiOrbitRebuildEntry{}
	multiOrbitRebuildCache.mu.Unlock()
	mixedOrbitRescueCache.mu.Lock()
	mixedOrbitRescueCache.m = map[string]mixedOrbitRescueEntry{}
	mixedOrbitRescueCache.mu.Unlock()
}

type rescueMemoSnapshot struct {
	soleHits, soleRebinds, soleDeclines    int64
	multiHits, multiRebinds, multiDeclines int64
}

func snapshotRescueMemoStats() rescueMemoSnapshot {
	return rescueMemoSnapshot{
		soleHits:      rescueMemoStats.soleHits.Load(),
		soleRebinds:   rescueMemoStats.soleRebinds.Load(),
		soleDeclines:  rescueMemoStats.soleRebindDeclines.Load(),
		multiHits:     rescueMemoStats.multiHits.Load(),
		multiRebinds:  rescueMemoStats.multiRebinds.Load(),
		multiDeclines: rescueMemoStats.multiRebindDeclines.Load(),
	}
}

// assertTermBoundTo fails unless every extension-bound value inside term (Argument, and VerifyAs
// recursively) is bound to exactly ext, the same pointer.
func assertTermBoundTo(t *testing.T, label string, term LogTerm, ext *AlgebraicExtension) {
	t.Helper()
	if term.Argument != nil && term.Argument.Extension != ext {
		t.Errorf("%s: Argument is bound to extension %p, want %p", label, term.Argument.Extension, ext)
	}
	for i, v := range term.VerifyAs {
		assertTermBoundTo(t, fmt.Sprintf("%s.VerifyAs[%d]", label, i), v, ext)
	}
}

func countArguments(terms []LogTerm) int {
	n := 0
	for _, tm := range terms {
		if tm.Argument != nil {
			n++
		}
		n += countArguments(tm.VerifyAs)
	}
	return n
}

// rebindTestExtension is y^3 = 1 + x^3 as a fresh object each call.
func rebindTestExtension() *AlgebraicExtension {
	x := polynomial.NewPolyVar("x")
	M := x.Mul(x).Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1)))
	return lbk5Extension(M, 3)
}

// rebindTestFunction is c*y^k bound to ext.
func rebindTestFunction(ext *AlgebraicExtension, c int64, k int) *AlgebraicFunction {
	return NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", polynomial.NewRationalConst(big.NewRat(c, 1)), k), ext)
}

// ---------------------------------------------------------------------------------------------
// (a) re-entry with a fresh extension object, on the live log-part path
// ---------------------------------------------------------------------------------------------

// TestRescueMemoRebind_SoleOrbitReentryWithFreshExtension re-enters IntegrateLogPart on the same
// integrand over a SECOND, freshly built extension object that prints identically. The family is
// y/((c + d x^3)(a + b x^3)) with ad = 2bc on y^3 = a + b x^3, whose sole residue orbit is
// rescued by the order-l divisor sum (k_divisor_sum_order.go, Ferratica-8nqp) and memoized
// in soleOrbitRescueCache. The second call must not panic, must be a memo HIT that RE-BINDS, and
// the returned terms must verify exactly against the second function.
func TestRescueMemoRebind_SoleOrbitReentryWithFreshExtension(t *testing.T) {
	resetRescueMemosForTest(t)
	fx1 := c557Family(t, 1, 1, 1, 2)
	fx2 := c557Family(t, 1, 1, 1, 2)
	if fx1.basis.Extension == fx2.basis.Extension {
		t.Fatalf("the fixtures share one extension object; the test needs two")
	}
	if fx1.basis.Extension.MinimalPoly.String() != fx2.basis.Extension.MinimalPoly.String() {
		t.Fatalf("the two extensions must print identically")
	}

	start := time.Now()
	terms1, err := IntegrateLogPart(fx1.h, fx1.basis, fx1.D, fx1.field, nil)
	cold := time.Since(start)
	if err != nil || len(terms1) == 0 {
		t.Fatalf("first IntegrateLogPart: terms=%d err=%v", len(terms1), err)
	}
	if v, mm, verr := verifyLogPartDerivative(fx1.h, terms1, fx1.basis, fx1.D, fx1.field); verr != nil || !v || mm {
		t.Fatalf("first terms failed exact verification: verified=%v mismatch=%v err=%v", v, mm, verr)
	}
	for _, tm := range terms1 {
		assertTermBoundTo(t, "first call", tm, fx1.basis.Extension)
	}
	before := snapshotRescueMemoStats()

	start = time.Now()
	terms2, err := IntegrateLogPart(fx2.h, fx2.basis, fx2.D, fx2.field, nil) // must not panic
	warm := time.Since(start)
	if err != nil || len(terms2) == 0 {
		t.Fatalf("re-entry IntegrateLogPart: terms=%d err=%v", len(terms2), err)
	}
	after := snapshotRescueMemoStats()
	t.Logf("cold %s, re-entry over a fresh extension %s; sole hits +%d, rebinds +%d, declines +%d",
		cold.Round(time.Millisecond), warm.Round(time.Millisecond),
		after.soleHits-before.soleHits, after.soleRebinds-before.soleRebinds, after.soleDeclines-before.soleDeclines)

	if after.soleHits-before.soleHits < 1 {
		t.Fatalf("the re-entry did not hit the sole-orbit memo (hits %d -> %d): the key does not survive a fresh extension object",
			before.soleHits, after.soleHits)
	}
	if after.soleRebinds-before.soleRebinds < 1 {
		t.Fatalf("the hit did not re-bind (rebinds %d -> %d) although the extension object differs", before.soleRebinds, after.soleRebinds)
	}
	if after.soleDeclines != before.soleDeclines {
		t.Fatalf("a re-bind was declined on a same-model extension")
	}
	for _, tm := range terms2 {
		assertTermBoundTo(t, "re-entry", tm, fx2.basis.Extension)
	}
	// The memo entry itself now records the second object.
	soleOrbitRescueCache.mu.Lock()
	rebound := 0
	for _, e := range soleOrbitRescueCache.m {
		if e.term != nil && e.ext == fx2.basis.Extension {
			rebound++
		}
		if e.ext == fx1.basis.Extension && e.term != nil {
			t.Errorf("a memo entry still points at the first extension object after the re-bind")
		}
	}
	soleOrbitRescueCache.mu.Unlock()
	if rebound == 0 {
		t.Errorf("no memo entry is bound to the second extension object")
	}
	// The exact derivative gate, run independently against the SECOND function and basis.
	if v, mm, verr := verifyLogPartDerivative(fx2.h, terms2, fx2.basis, fx2.D, fx2.field); verr != nil || !v || mm {
		t.Fatalf("re-bound terms failed exact verification against the second function: verified=%v mismatch=%v err=%v", v, mm, verr)
	}
	// And a re-entry over the FIRST object again (a pass that comes back to it) re-binds back.
	terms3, err := IntegrateLogPart(fx1.h, fx1.basis, fx1.D, fx1.field, nil)
	if err != nil || len(terms3) == 0 {
		t.Fatalf("third IntegrateLogPart: terms=%d err=%v", len(terms3), err)
	}
	for _, tm := range terms3 {
		assertTermBoundTo(t, "third call", tm, fx1.basis.Extension)
	}
}

// TestRescueMemoRebind_MultiOrbitReentryWithFreshExtension is the same re-entry for
// rebuildMultiOrbitLogPart: 1/(x y) on y^3 = 1 - x^3 (the Fermat cubic) has several residue orbits,
// one of them rational, so the memoized terms include a term whose Argument is an
// *AlgebraicFunction bound to the extension object.
func TestRescueMemoRebind_MultiOrbitReentryWithFreshExtension(t *testing.T) {
	resetRescueMemosForTest(t)
	build := func() (*AlgebraicFunction, *IntegralBasis, *polynomial.DiffOperator) {
		basis := fermatCubicBasis(t)
		den := polynomial.NewPolyVar("x").Mul(
			polynomial.NewPolyConst(big.NewRat(1, 1)).Sub(
				polynomial.NewPolyVar("x").Mul(polynomial.NewPolyVar("x")).Mul(polynomial.NewPolyVar("x"))))
		h := NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y",
			polynomial.NewRationalFunc(polynomial.NewPolyConst(big.NewRat(1, 1)), den), 2), basis.Extension)
		return h, basis, polynomial.CreateBaseDiffOperator("x")
	}
	h1, basis1, D1 := build()
	h2, basis2, D2 := build()
	if basis1.Extension == basis2.Extension {
		t.Fatalf("the two bases share one extension object")
	}

	terms1, ok := rebuildMultiOrbitLogPart(h1, basis1, D1, nil)
	if !ok || len(terms1) == 0 {
		t.Fatalf("first rebuild declined")
	}
	before := snapshotRescueMemoStats()
	terms2, ok := rebuildMultiOrbitLogPart(h2, basis2, D2, nil) // must not panic
	if !ok || len(terms2) == 0 {
		t.Fatalf("re-entry rebuild declined")
	}
	after := snapshotRescueMemoStats()
	t.Logf("multi-orbit hits +%d, rebinds +%d, declines +%d; %d term(s), %d with an Argument",
		after.multiHits-before.multiHits, after.multiRebinds-before.multiRebinds, after.multiDeclines-before.multiDeclines,
		len(terms2), countArguments(terms2))
	if after.multiHits-before.multiHits != 1 || after.multiRebinds-before.multiRebinds != 1 {
		t.Fatalf("want exactly one memo hit that re-binds, got hits %+d rebinds %+d",
			after.multiHits-before.multiHits, after.multiRebinds-before.multiRebinds)
	}
	for _, tm := range terms2 {
		assertTermBoundTo(t, "re-entry", tm, basis2.Extension)
	}
	if v, mm, verr := verifyLogPartDerivative(h2, terms2, basis2, D2); verr != nil || !v || mm {
		t.Fatalf("re-bound terms failed exact verification: verified=%v mismatch=%v err=%v", v, mm, verr)
	}
	// A term with an Argument is the one that panicked: it must now combine with the second function.
	for _, tm := range terms2 {
		if tm.Argument != nil {
			_ = h2.Add(tm.Argument) // panics "cannot add elements from different extensions" if still bound to the first
		}
	}
}

// TestRescueMemoRebind_ConstantFieldIsPartOfTheReentryKey: a re-entry whose function and
// extension are identical but whose constant field differs must MISS. The second fixture's
// operator declares an extra free parameter q (D.ConstantVars), which changes the meaning of the
// names without touching a single printed string.
func TestRescueMemoRebind_ConstantFieldIsPartOfTheReentryKey(t *testing.T) {
	resetRescueMemosForTest(t)
	fx1 := c557Family(t, 1, 1, 1, 2)
	fx2 := c557Family(t, 1, 1, 1, 2)
	fx2.D.ConstantVars = map[string]bool{"q": true}
	fx2.field.DerivOp = fx2.D

	if _, err := IntegrateLogPart(fx1.h, fx1.basis, fx1.D, fx1.field, nil); err != nil {
		t.Fatalf("first IntegrateLogPart: %v", err)
	}
	before := snapshotRescueMemoStats()
	terms2, err := IntegrateLogPart(fx2.h, fx2.basis, fx2.D, fx2.field, nil)
	if err != nil || len(terms2) == 0 {
		t.Fatalf("second IntegrateLogPart: terms=%d err=%v", len(terms2), err)
	}
	after := snapshotRescueMemoStats()
	if after.soleHits != before.soleHits {
		t.Fatalf("a re-entry over a DIFFERENT constant field hit the memo (%d -> %d)", before.soleHits, after.soleHits)
	}
	if v, mm, verr := verifyLogPartDerivative(fx2.h, terms2, fx2.basis, fx2.D, fx2.field); verr != nil || !v || mm {
		t.Fatalf("terms over the second constant field failed exact verification: verified=%v mismatch=%v err=%v", v, mm, verr)
	}
}

// ---------------------------------------------------------------------------------------------
// (b) different constant fields never share an entry
// ---------------------------------------------------------------------------------------------

// TestRescueMemoKey_ConstantFieldSeparatesNamesThatPrintTheSame: the same printed f and minimal
// polynomial, with the name a (a) a free parameter, (b) an algebraic constant with a^2 = 2, (c) the
// other root of the same polynomial, (d) a tower generator, (e) absent. Every pair must key apart,
// and equal presentations built from fresh objects must key together.
func TestRescueMemoKey_ConstantFieldSeparatesNamesThatPrintTheSame(t *testing.T) {
	ext := rebindTestExtension()
	basis := &IntegralBasis{Extension: ext}
	f := rebindTestFunction(ext, 1, 1)
	factor := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(1, 1)), 3).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 81))))
	a2minus2 := func() *polynomial.PolyMV {
		a := polynomial.NewPolyVar("a")
		return a.Mul(a).Sub(polynomial.NewPolyConst(big.NewRat(2, 1)))
	}

	type setup struct {
		name  string
		D     *polynomial.DiffOperator
		field *polynomial.DifferentialField
	}
	build := func() []setup {
		var out []setup

		out = append(out, setup{"absent (nil field)", polynomial.CreateBaseDiffOperator("x"), nil})

		fFree := polynomial.NewDifferentialField("x")
		fFree.DerivOp.ConstantVars = map[string]bool{"a": true}
		out = append(out, setup{"a free parameter", fFree.DerivOp, fFree})

		fAlg := polynomial.NewDifferentialField("x")
		if err := fAlg.AddAlgebraicConstant(a2minus2(), "a", 0); err != nil {
			t.Fatalf("AddAlgebraicConstant: %v", err)
		}
		out = append(out, setup{"a algebraic, a^2 = 2, root 0", fAlg.DerivOp, fAlg})

		fAlg1 := polynomial.NewDifferentialField("x")
		if err := fAlg1.AddAlgebraicConstant(a2minus2(), "a", 1); err != nil {
			t.Fatalf("AddAlgebraicConstant: %v", err)
		}
		out = append(out, setup{"a algebraic, a^2 = 2, root 1", fAlg1.DerivOp, fAlg1})

		fAlg3 := polynomial.NewDifferentialField("x")
		a := polynomial.NewPolyVar("a")
		if err := fAlg3.AddAlgebraicConstant(a.Mul(a).Sub(polynomial.NewPolyConst(big.NewRat(3, 1))), "a", 0); err != nil {
			t.Fatalf("AddAlgebraicConstant: %v", err)
		}
		out = append(out, setup{"a algebraic, a^2 = 3", fAlg3.DerivOp, fAlg3})

		fTower := polynomial.NewDifferentialField("x")
		fTower.Extensions = append(fTower.Extensions, &polynomial.Extension{
			Var: "a", Type: polynomial.ExtensionExp, Operand: polynomial.NewRationalConst(big.NewRat(1, 1)),
			Deriv: polynomial.NewRationalConst(big.NewRat(1, 1)),
		})
		out = append(out, setup{"a an exp tower generator", fTower.DerivOp, fTower})

		fTowerLog := polynomial.NewDifferentialField("x")
		fTowerLog.Extensions = append(fTowerLog.Extensions, &polynomial.Extension{
			Var: "a", Type: polynomial.ExtensionLog, Operand: polynomial.NewRationalConst(big.NewRat(1, 1)),
			Deriv: polynomial.NewRationalConst(big.NewRat(1, 1)),
		})
		out = append(out, setup{"a a log tower generator", fTowerLog.DerivOp, fTowerLog})

		// The same algebraic constant as fAlg, with canonical constant arithmetic requested: the
		// field PRS is not the same computation, so it is not the same presentation.
		fCanon := polynomial.NewDifferentialField("x")
		if err := fCanon.AddAlgebraicConstant(a2minus2(), "a", 0); err != nil {
			t.Fatalf("AddAlgebraicConstant: %v", err)
		}
		fCanon.CanonicalConstantArithmetic = true
		out = append(out, setup{"a algebraic, a^2 = 2, root 0, canonical arithmetic", fCanon.DerivOp, fCanon})

		// A derivation that differs: D(t) for a name t.
		dDer := polynomial.CreateBaseDiffOperator("x")
		dDer.VarDeriv["t"] = polynomial.NewRationalConst(big.NewRat(1, 1))
		out = append(out, setup{"D(t) = 1", dDer, nil})
		return out
	}

	a, b := build(), build() // two independent copies of every presentation
	for i := range a {
		keyA := soleOrbitRescueKey(f, factor, basis, a[i].D, a[i].field)
		keyB := soleOrbitRescueKey(f, factor, basis, b[i].D, b[i].field)
		if keyA != keyB {
			t.Errorf("%s: equal presentations built from fresh objects key apart:\n  %s\n  %s", a[i].name, keyA, keyB)
		}
		mkA := multiOrbitRebuildKey(f, basis, a[i].D, a[i].field)
		mkB := multiOrbitRebuildKey(f, basis, b[i].D, b[i].field)
		if mkA != mkB {
			t.Errorf("%s: multi-orbit keys of equal presentations differ", a[i].name)
		}
		for j := range a {
			if i == j {
				continue
			}
			if soleOrbitRescueKey(f, factor, basis, a[i].D, a[i].field) == soleOrbitRescueKey(f, factor, basis, a[j].D, a[j].field) {
				t.Errorf("%q and %q share a sole-orbit key", a[i].name, a[j].name)
			}
			if multiOrbitRebuildKey(f, basis, a[i].D, a[i].field) == multiOrbitRebuildKey(f, basis, a[j].D, a[j].field) {
				t.Errorf("%q and %q share a multi-orbit key", a[i].name, a[j].name)
			}
			Rz := factor
			if mixedOrbitRescueKey(f, Rz, basis, a[i].D, a[i].field) == mixedOrbitRescueKey(f, Rz, basis, a[j].D, a[j].field) {
				t.Errorf("%q and %q share a mixed-orbit key", a[i].name, a[j].name)
			}
		}
	}

	// A parameter declared on the operator alone (nil field) is the same presentation as the same
	// parameter declared on the field's own operator: the signature reads content, not where it lives.
	dParam := polynomial.CreateBaseDiffOperator("x")
	dParam.ConstantVars = map[string]bool{"a": true}
	for _, st := range a {
		if st.name == "a free parameter" &&
			soleOrbitRescueKey(f, factor, basis, dParam, nil) != soleOrbitRescueKey(f, factor, basis, st.D, st.field) {
			t.Errorf("a free parameter on D alone and on the field's operator are one presentation")
		}
	}
	if soleOrbitRescueKey(f, factor, basis, dParam, nil) == soleOrbitRescueKey(f, factor, basis, polynomial.CreateBaseDiffOperator("x"), nil) {
		t.Errorf("declaring the parameter a on D must change the key")
	}

	// The mixed memo is pointer-keyed ON PURPOSE: a different object with the same presentation is
	// a different key there, and the same object is the same key.
	ext2 := rebindTestExtension()
	basis2 := &IntegralBasis{Extension: ext2}
	if mixedOrbitRescueKey(f, factor, basis, nil, nil) == mixedOrbitRescueKey(f, factor, basis2, nil, nil) {
		t.Errorf("the mixed-orbit key must name the extension object")
	}
	if mixedOrbitRescueKey(f, factor, basis, nil, nil) != mixedOrbitRescueKey(f, factor, basis, nil, nil) {
		t.Errorf("the mixed-orbit key of one object must be stable")
	}
	// ... while the two re-binding memos' keys survive a fresh object.
	if soleOrbitRescueKey(f, factor, basis, nil, nil) != soleOrbitRescueKey(f, factor, basis2, nil, nil) {
		t.Errorf("the sole-orbit key must not name the extension object")
	}
	// A different MinimalPoly, BaseVar or ExtVar is a different presentation.
	x := polynomial.NewPolyVar("x")
	other := lbk5Extension(x.Mul(x).Mul(x).Add(polynomial.NewPolyConst(big.NewRat(2, 1))), 3)
	if soleOrbitRescueKey(f, factor, basis, nil, nil) == soleOrbitRescueKey(f, factor, &IntegralBasis{Extension: other}, nil, nil) {
		t.Errorf("different minimal polynomials share a key")
	}
	renamed := NewAlgebraicExtension(ext.MinimalPoly, "x", "w")
	if soleOrbitRescueKey(f, factor, basis, nil, nil) == soleOrbitRescueKey(f, factor, &IntegralBasis{Extension: renamed}, nil, nil) {
		t.Errorf("different extension variables share a key")
	}
	rebased := NewAlgebraicExtension(ext.MinimalPoly, "t", "y")
	if soleOrbitRescueKey(f, factor, basis, nil, nil) == soleOrbitRescueKey(f, factor, &IntegralBasis{Extension: rebased}, nil, nil) {
		t.Errorf("different base variables share a key")
	}
}

// TestRescueMemoKey_TrivialConstantFieldsAreOnePresentation: the signature must not OVER-partition.
// The pipeline hands the same integrand to IntegrateLogPart with a nil field and with the empty
// field it builds itself, with a derivation object of its own, and the memos exist to make that
// second call free. A nil field, an empty field, an empty field with another derivation object of
// equal content, a flag that is a no-op without algebraic constants, and an empty ConstField are
// ONE presentation.
func TestRescueMemoKey_TrivialConstantFieldsAreOnePresentation(t *testing.T) {
	ext := rebindTestExtension()
	basis := &IntegralBasis{Extension: ext}
	f := rebindTestFunction(ext, 1, 1)
	factor := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(1, 1)), 3).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 81))))

	D := polynomial.CreateBaseDiffOperator("x")
	want := soleOrbitRescueKey(f, factor, basis, D, nil)

	empty := polynomial.NewDifferentialField("x")
	noop := polynomial.NewDifferentialField("x")
	noop.CanonicalConstantArithmetic = true // UseCanonicalConstantArithmetic is false without algebraic constants
	emptyConst := polynomial.NewDifferentialField("x")
	emptyConst.ConstField = &polynomial.ConstantFieldSpec{ConstVar: "c1"}
	emptyParams := polynomial.NewDifferentialField("x")
	emptyParams.DerivOp.ConstantVars = map[string]bool{"p": false} // a false entry declares nothing
	for name, fld := range map[string]*polynomial.DifferentialField{
		"empty field": empty, "flag without constants": noop, "empty ConstField": emptyConst, "false ConstantVars entry": emptyParams,
	} {
		for dName, d := range map[string]*polynomial.DiffOperator{"the caller's D": D, "the field's own D": fld.DerivOp, "a clone of D": D.Clone()} {
			if got := soleOrbitRescueKey(f, factor, basis, d, fld); got != want {
				t.Errorf("%s with %s keys apart from the nil field:\n  %s\n  %s", name, dName, got, want)
			}
		}
	}
	// A derivation of different CONTENT in the field is a different presentation.
	other := polynomial.NewDifferentialField("x")
	other.DerivOp.VarDeriv["t"] = polynomial.NewRationalConst(big.NewRat(1, 1))
	if soleOrbitRescueKey(f, factor, basis, D, other) == want {
		t.Errorf("a field whose own derivation differs from D must key apart")
	}
}

// TestRescueMemoRebind_PipelineReentryDoesNotAddAnEntry: IntegrateWithField on the same integrand
// after IntegrateLogPart(nil field) re-enters with the empty field it builds, and must land on the
// SAME memo entry. The key must not over-partition: while a nil field and the empty field it builds
// itself keyed apart, TestMixedResidueFullDivisorReduction_CertifiesMultiPlaceOrbit went from 2.2 s
// to 3.0 s on the duplicate rescue.
func TestRescueMemoRebind_PipelineReentryDoesNotAddAnEntry(t *testing.T) {
	resetRescueMemosForTest(t)
	fx := lbk5Cubic(t, 3, false)
	if _, err := IntegrateLogPart(fx.h, fx.basis, fx.D, nil, nil); err == nil {
		t.Fatalf("fixture assumption broken: (1+x^3)^(1/3)/(1+3x^3)^2 must not have an elementary log part")
	}
	soleOrbitRescueCache.mu.Lock()
	entries := len(soleOrbitRescueCache.m)
	soleOrbitRescueCache.mu.Unlock()
	if entries == 0 {
		t.Fatalf("fixture assumption broken: the sole-orbit rescue was never memoized")
	}
	if _, err := IntegrateWithField(fx.f, fx.basis, fx.D, nil); err != nil {
		t.Fatalf("IntegrateWithField: %v", err)
	}
	soleOrbitRescueCache.mu.Lock()
	defer soleOrbitRescueCache.mu.Unlock()
	if len(soleOrbitRescueCache.m) != entries {
		for k := range soleOrbitRescueCache.m {
			t.Logf("key: %.300s", k)
		}
		t.Fatalf("the pipeline re-entry created %d new sole-orbit memo entries instead of hitting the existing one",
			len(soleOrbitRescueCache.m)-entries)
	}
}

// TestRescueMemoLookup_DifferentConstantFieldIsAMiss drives the memos themselves: an entry stored
// under one constant field is invisible under another, visible under an equal one, and a hit under a
// fresh extension object comes back re-bound.
func TestRescueMemoLookup_DifferentConstantFieldIsAMiss(t *testing.T) {
	resetRescueMemosForTest(t)
	ext := rebindTestExtension()
	basis := &IntegralBasis{Extension: ext}
	f := rebindTestFunction(ext, 1, 1)
	factor := polynomial.NewPolyOverFieldMonomial("z", polynomial.NewRationalConst(big.NewRat(1, 1)), 3).
		Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 81))))

	fFree := polynomial.NewDifferentialField("x")
	fFree.DerivOp.ConstantVars = map[string]bool{"a": true}
	fAlg := polynomial.NewDifferentialField("x")
	a := polynomial.NewPolyVar("a")
	if err := fAlg.AddAlgebraicConstant(a.Mul(a).Sub(polynomial.NewPolyConst(big.NewRat(2, 1))), "a", 0); err != nil {
		t.Fatalf("AddAlgebraicConstant: %v", err)
	}

	stored := LogTerm{Argument: rebindTestFunction(ext, 3, 1), Coeff: polynomial.NewRationalConst(big.NewRat(1, 6)), ResidueScale: 2}
	keyFree := soleOrbitRescueKey(f, factor, basis, fFree.DerivOp, fFree)
	soleOrbitRescueStore(keyFree, ext, &stored)
	mkFree := multiOrbitRebuildKey(f, basis, fFree.DerivOp, fFree)
	multiOrbitRebuildStore(mkFree, ext, []LogTerm{stored})

	keyAlg := soleOrbitRescueKey(f, factor, basis, fAlg.DerivOp, fAlg)
	if got, hit := soleOrbitRescueLookup(keyAlg, ext); hit {
		t.Fatalf("an entry stored over the free parameter a was returned over the algebraic constant a: %v", got)
	}
	if got, hit := multiOrbitRebuildLookup(multiOrbitRebuildKey(f, basis, fAlg.DerivOp, fAlg), ext); hit {
		t.Fatalf("a multi-orbit entry stored over the free parameter a was returned over the algebraic constant a: %v", got)
	}

	// The equal presentation, from fresh objects, hits and is re-bound.
	ext2 := rebindTestExtension()
	basis2 := &IntegralBasis{Extension: ext2}
	fFree2 := polynomial.NewDifferentialField("x")
	fFree2.DerivOp.ConstantVars = map[string]bool{"a": true}
	f2 := rebindTestFunction(ext2, 1, 1)
	got, hit := soleOrbitRescueLookup(soleOrbitRescueKey(f2, factor, basis2, fFree2.DerivOp, fFree2), ext2)
	if !hit || got == nil {
		t.Fatalf("an equal presentation over a fresh extension and field must hit")
	}
	if got.Argument.Extension != ext2 {
		t.Errorf("the hit is not re-bound to the caller's extension")
	}
	if stored.Argument.Extension != ext {
		t.Errorf("re-binding mutated the stored term's own binding")
	}
	gotMulti, hit := multiOrbitRebuildLookup(multiOrbitRebuildKey(f2, basis2, fFree2.DerivOp, fFree2), ext2)
	if !hit || len(gotMulti) != 1 || gotMulti[0].Argument.Extension != ext2 {
		t.Fatalf("multi-orbit: an equal presentation over a fresh extension must hit and be re-bound (hit=%v)", hit)
	}

	// A remembered FAILURE (nil term) is a hit for any object of the same presentation.
	soleOrbitRescueStore("failed-key", ext, nil)
	if got, hit := soleOrbitRescueLookup("failed-key", ext2); !hit || got != nil {
		t.Fatalf("a remembered failure must stay a hit with a nil term, got hit=%v term=%v", hit, got)
	}
	multiOrbitRebuildStore("failed-multi-key", ext, nil)
	if got, hit := multiOrbitRebuildLookup("failed-multi-key", ext2); !hit || got != nil {
		t.Fatalf("a remembered multi-orbit failure must stay a hit with nil terms, got hit=%v terms=%v", hit, got)
	}

	// A term bound to a DIFFERENT model than the caller's is a miss, never an unbound hit.
	x := polynomial.NewPolyVar("x")
	other := lbk5Extension(x.Mul(x).Mul(x).Add(polynomial.NewPolyConst(big.NewRat(2, 1))), 3)
	soleOrbitRescueStore("model-key", ext, &stored)
	declines := rescueMemoStats.soleRebindDeclines.Load()
	if got, hit := soleOrbitRescueLookup("model-key", other); hit {
		t.Fatalf("a term bound to y^3 = 1+x^3 was returned for y^3 = 2+x^3: %v", got)
	}
	if rescueMemoStats.soleRebindDeclines.Load() != declines+1 {
		t.Errorf("the refused re-bind was not counted")
	}
	multiOrbitRebuildStore("model-multi-key", ext, []LogTerm{stored})
	if got, hit := multiOrbitRebuildLookup("model-multi-key", other); hit {
		t.Fatalf("multi-orbit terms bound to y^3 = 1+x^3 were returned for y^3 = 2+x^3: %v", got)
	}
}

// ---------------------------------------------------------------------------------------------
// (c) rebindLogTerm, shape by shape
// ---------------------------------------------------------------------------------------------

// TestRebindLogTerm_EveryExtensionBoundFieldIsHandled enumerates LogTerm by reflection. The
// extension-bound fields are exactly Argument and VerifyAs; a new field of a type that can carry an
// extension (an *AlgebraicFunction, an *AlgebraicExtension, a LogTerm, or a collection of them)
// fails here, so that rebindLogTerm is extended before such a term can be returned unbound.
func TestRebindLogTerm_EveryExtensionBoundFieldIsHandled(t *testing.T) {
	var carriers func(reflect.Type) bool
	carriers = func(ty reflect.Type) bool {
		switch ty.Kind() {
		case reflect.Ptr, reflect.Slice, reflect.Array:
			return carriers(ty.Elem())
		case reflect.Map:
			return carriers(ty.Key()) || carriers(ty.Elem())
		case reflect.Struct:
			return ty == reflect.TypeOf(AlgebraicFunction{}) || ty == reflect.TypeOf(AlgebraicExtension{}) || ty == reflect.TypeOf(LogTerm{})
		case reflect.Interface, reflect.Func, reflect.Chan:
			return true // opaque: cannot be proved free of extensions
		}
		return false
	}
	handled := map[string]bool{"Argument": true, "VerifyAs": true}
	known := map[string]bool{ // fields proved not to carry an extension: plain polynomial data or scalars
		"Coeff": true, "CoeffPoly": true, "AlgArgument": true, "RootCoeffPoly": true,
		"ResidueScale": true, "IsArcsin": true, "IsArctan": true, "ExplicitQuadratic": true,
		"ExplicitRootPair": true, "ExplicitRootPairConstantNorm": true, "BaseFieldArgument": true,
	}
	ty := reflect.TypeOf(LogTerm{})
	for i := 0; i < ty.NumField(); i++ {
		fld := ty.Field(i)
		switch {
		case handled[fld.Name]:
			if !carriers(fld.Type) {
				t.Errorf("field %s is listed as extension-bound but its type %s cannot carry an extension", fld.Name, fld.Type)
			}
		case known[fld.Name]:
			if carriers(fld.Type) {
				t.Errorf("field %s (%s) can carry an extension but rebindLogTerm does not handle it", fld.Name, fld.Type)
			}
		default:
			t.Errorf("LogTerm has a new field %s (%s): decide whether it is extension-bound and update rebindLogTerm "+
				"and this test", fld.Name, fld.Type)
		}
	}
	// The AlgebraicFunction wrapper itself: only Rep and Extension.
	af := reflect.TypeOf(AlgebraicFunction{})
	if af.NumField() != 2 {
		t.Errorf("AlgebraicFunction has %d fields; rebindAlgebraicFunction copies Rep and Extension only", af.NumField())
	}
	ae := reflect.TypeOf(AlgebraicExtension{})
	if ae.NumField() != 3 {
		t.Errorf("AlgebraicExtension has %d fields; presentation equality assumes (MinimalPoly, BaseVar, ExtVar) only", ae.NumField())
	}
}

func TestRebindLogTerm_SupportedShapes(t *testing.T) {
	ext1 := rebindTestExtension()
	ext2 := rebindTestExtension()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	zPoly := polynomial.NewPolyOverFieldMonomial("z", one, 2).Sub(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(1, 6))))
	zArg := polynomial.NewPolyOverFieldMonomial("z", one, 1).Add(polynomial.NewPolyOverFieldConst(polynomial.NewRationalConst(big.NewRat(2, 1))))

	shapes := []struct {
		name string
		term LogTerm
	}{
		{"rational coefficient with Argument", LogTerm{
			Coeff: polynomial.NewRationalConst(big.NewRat(1, 3)), Argument: rebindTestFunction(ext1, 2, 1), ResidueScale: 2}},
		{"RootSum (CoeffPoly, AlgArgument), no Argument", LogTerm{CoeffPoly: zPoly, AlgArgument: zArg}},
		{"RootSum with RootCoeffPoly", LogTerm{CoeffPoly: zPoly, AlgArgument: zArg, RootCoeffPoly: zArg, ResidueScale: 3}},
		{"arctan with Argument", LogTerm{Coeff: polynomial.NewRationalConst(big.NewRat(1, 2)), Argument: rebindTestFunction(ext1, 5, 2), IsArctan: true}},
		{"arcsin with Argument", LogTerm{Coeff: one, Argument: rebindTestFunction(ext1, 7, 1), IsArcsin: true}},
		{"VerifyAs, two levels", LogTerm{
			CoeffPoly: zPoly, AlgArgument: zArg,
			VerifyAs: []LogTerm{
				{Coeff: one, Argument: rebindTestFunction(ext1, 2, 1)},
				{Coeff: one, Argument: rebindTestFunction(ext1, 3, 2), VerifyAs: []LogTerm{{Coeff: one, Argument: rebindTestFunction(ext1, 4, 1)}}},
			}}},
		{"empty term", LogTerm{}},
	}
	for _, sh := range shapes {
		sh := sh
		t.Run(sh.name, func(t *testing.T) {
			origStr := sh.term.String()
			origArgs := countArguments([]LogTerm{sh.term})
			got, ok := rebindLogTerm(sh.term, ext2)
			if !ok {
				t.Fatalf("rebindLogTerm declined a supported shape")
			}
			assertTermBoundTo(t, "rebound", got, ext2)
			if countArguments([]LogTerm{got}) != origArgs {
				t.Errorf("the number of Arguments changed: %d -> %d", origArgs, countArguments([]LogTerm{got}))
			}
			// The original is untouched and still bound to the first extension.
			assertTermBoundTo(t, "original", sh.term, ext1)
			if sh.term.String() != origStr || got.String() != origStr {
				t.Errorf("the printed term changed: %q -> %q (original now %q)", origStr, got.String(), sh.term.String())
			}
			// Scalars and plain data carry over exactly.
			if got.ResidueScale != sh.term.ResidueScale || got.IsArcsin != sh.term.IsArcsin || got.IsArctan != sh.term.IsArctan {
				t.Errorf("scalar fields changed")
			}
			if (got.Coeff == nil) != (sh.term.Coeff == nil) || (got.Coeff != nil && got.Coeff.String() != sh.term.Coeff.String()) {
				t.Errorf("Coeff changed")
			}
			for _, pair := range [][2]*polynomial.PolyOverField{
				{got.CoeffPoly, sh.term.CoeffPoly}, {got.AlgArgument, sh.term.AlgArgument}, {got.RootCoeffPoly, sh.term.RootCoeffPoly},
			} {
				if (pair[0] == nil) != (pair[1] == nil) {
					t.Fatalf("a polynomial field appeared or vanished")
				}
				if pair[0] != nil {
					if pair[0].String() != pair[1].String() {
						t.Errorf("polynomial field changed: %s -> %s", pair[1], pair[0])
					}
					if pair[0] == pair[1] || (pair[0].Head != nil && pair[0].Head == pair[1].Head) {
						t.Errorf("polynomial field is aliased with the original, not copied")
					}
				}
			}
			if got.Argument != nil && got.Argument.Rep == sh.term.Argument.Rep {
				t.Errorf("Argument.Rep is aliased with the original")
			}
			// The hazard itself: the rebound Argument combines with ext2-bound functions.
			if got.Argument != nil {
				_ = rebindTestFunction(ext2, 1, 1).Add(got.Argument)
				_ = rebindTestFunction(ext2, 1, 1).Mul(got.Argument)
			}
			// The original's Argument does NOT combine with ext2 (that is what the rebind fixes).
			if sh.term.Argument != nil {
				func() {
					defer func() {
						if recover() == nil {
							t.Errorf("fixture assumption broken: an extension-1 function combined with an extension-2 one")
						}
					}()
					_ = rebindTestFunction(ext2, 1, 1).Add(sh.term.Argument)
				}()
			}
		})
	}

	// The identity re-bind (same object) is also exact.
	term := LogTerm{Coeff: one, Argument: rebindTestFunction(ext1, 2, 1)}
	if got, ok := rebindLogTerm(term, ext1); !ok || got.Argument.Extension != ext1 {
		t.Errorf("re-binding onto the same extension must succeed and stay bound to it")
	}
	// rebindLogTerms rebinds a slice, all of it.
	got, ok := rebindLogTerms([]LogTerm{term, {CoeffPoly: zPoly, AlgArgument: zArg}}, ext2)
	if !ok || len(got) != 2 || got[0].Argument.Extension != ext2 {
		t.Errorf("rebindLogTerms failed on a supported slice")
	}
	if got, ok := rebindLogTerms(nil, ext2); !ok || got != nil {
		t.Errorf("rebindLogTerms(nil) must be (nil, true)")
	}
}

func TestRebindLogTerm_UnsupportedShapesDeclineWithoutAPartialResult(t *testing.T) {
	ext1 := rebindTestExtension()
	ext2 := rebindTestExtension()
	one := polynomial.NewRationalConst(big.NewRat(1, 1))
	x := polynomial.NewPolyVar("x")

	// A DIFFERENT model: y^3 = 2 + x^3, and a different degree, y^2 = 1 + x^3.
	otherModel := lbk5Extension(x.Mul(x).Mul(x).Add(polynomial.NewPolyConst(big.NewRat(2, 1))), 3)
	otherDegree := lbk5Extension(x.Mul(x).Mul(x).Add(polynomial.NewPolyConst(big.NewRat(1, 1))), 2)
	otherVar := NewAlgebraicExtension(ext1.MinimalPoly, "x", "w")

	good := LogTerm{Coeff: one, Argument: rebindTestFunction(ext1, 2, 1)}
	cases := []struct {
		name string
		term LogTerm
	}{
		{"Argument bound to another minimal polynomial", LogTerm{Coeff: one, Argument: rebindTestFunction(otherModel, 2, 1)}},
		{"Argument bound to another degree", LogTerm{Coeff: one, Argument: NewAlgebraicFunction(polynomial.NewPolyOverFieldMonomial("y", one, 1), otherDegree)}},
		{"Argument bound to another extension variable", LogTerm{Coeff: one, Argument: &AlgebraicFunction{Rep: rebindTestFunction(ext1, 2, 1).Rep, Extension: otherVar}}},
		{"Argument without an extension", LogTerm{Coeff: one, Argument: &AlgebraicFunction{Rep: rebindTestFunction(ext1, 2, 1).Rep}}},
		{"Argument without a representation", LogTerm{Coeff: one, Argument: &AlgebraicFunction{Extension: ext1}}},
		{"VerifyAs element bound to another model", LogTerm{CoeffPoly: good.CoeffPoly, VerifyAs: []LogTerm{good, {Coeff: one, Argument: rebindTestFunction(otherModel, 2, 1)}}}},
		{"nested VerifyAs element bound to another model", LogTerm{VerifyAs: []LogTerm{{VerifyAs: []LogTerm{{Argument: rebindTestFunction(otherModel, 2, 1)}}}}}},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			got, ok := rebindLogTerm(tc.term, ext2)
			if ok {
				t.Fatalf("rebindLogTerm accepted an unsupported shape and returned %v", got.String())
			}
			if got.Argument != nil || got.VerifyAs != nil || got.CoeffPoly != nil || got.AlgArgument != nil {
				t.Errorf("a declined re-bind returned a partial term: %+v", got)
			}
		})
	}

	// No target.
	if _, ok := rebindLogTerm(good, nil); ok {
		t.Errorf("re-binding onto a nil extension must decline")
	}
	if _, ok := rebindLogTerm(good, &AlgebraicExtension{BaseVar: "x", ExtVar: "y"}); ok {
		t.Errorf("re-binding onto an extension without a minimal polynomial must decline")
	}

	// All-or-nothing over a slice: one bad term declines the whole slice.
	if got, ok := rebindLogTerms([]LogTerm{good, cases[0].term}, ext2); ok || got != nil {
		t.Errorf("rebindLogTerms must decline the whole slice when one term cannot be re-bound")
	}

	// A malformed self-referential VerifyAs is a decline, not a stack overflow.
	cyc := make([]LogTerm, 1)
	cyc[0].VerifyAs = cyc
	if _, ok := rebindLogTerm(LogTerm{VerifyAs: cyc}, ext2); ok {
		t.Errorf("a cyclic VerifyAs must decline")
	}
}

// TestRescueMemoSignature_IsDeterministic: the signature must not depend on map iteration order or
// on pointer identity, or equal presentations would miss each other.
func TestRescueMemoSignature_IsDeterministic(t *testing.T) {
	ext := rebindTestExtension()
	mk := func() (*polynomial.DiffOperator, *polynomial.DifferentialField) {
		fld := polynomial.NewDifferentialField("x")
		fld.DerivOp.ConstantVars = map[string]bool{}
		for _, n := range []string{"p", "q", "r", "s", "u", "v", "w"} {
			fld.DerivOp.ConstantVars[n] = true
			fld.DerivOp.VarDeriv[n+"1"] = polynomial.NewRationalConst(big.NewRat(1, 1))
		}
		return fld.DerivOp, fld
	}
	D0, f0 := mk()
	want := rescuePresentationSignature(ext, D0, f0)
	for i := 0; i < 50; i++ {
		D, fld := mk()
		if got := rescuePresentationSignature(rebindTestExtension(), D, fld); got != want {
			t.Fatalf("the signature is not deterministic:\n  %s\n  %s", want, got)
		}
	}
}
