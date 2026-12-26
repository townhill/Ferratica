package polynomial

import (
	"errors"
	"math/big"
	"reflect"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
)

// Tests for the request-local memo of the registered algebraic integrator
// (Ferratica-vas6, algebraic_core_memo.go). The end-to-end tests through
// polynomial.IntegrateString live in algebraic_core_memo_e2e_test.go (package polynomial_test,
// which may import the algebraic package; this file may not).

// --- fixtures -------------------------------------------------------------------------------

func memoRat(n, d int64) *RationalFunc { return NewRationalConst(big.NewRat(n, d)) }

// memoTestInputs builds a fresh, self-consistent set of integrator inputs: the integrand 1/(x+1)
// over the cubic radical field y^3 = x. Every call builds new objects, so equal keys can only
// come from equal CONTENT, never from shared pointers.
func memoTestInputs(t *testing.T) (fNum, fDen *PolyOverField, ext *Extension, baseVar string, field *DifferentialField) {
	t.Helper()
	field = NewDifferentialField("x")
	// The radicand x lives in the coefficient field Q(x), not in the polynomial variable: subtracting
	// the polynomial "x" from y^3 mixed two variables and was read as y^3 - y (Ferratica-suq03).
	minPoly := NewPolyOverFieldMonomial("y", rationalOne, 3).Sub(
		NewPolyOverFieldConst(NewRationalFunc(NewPolyVar("x"), polyOne)))
	if err := field.AddAlgebraicExtension(minPoly, "y"); err != nil {
		t.Fatalf("AddAlgebraicExtension: %v", err)
	}
	fNum = NewPolyOverFieldConst(rationalOne)
	fDen = NewPolyOverFieldVar("x").Add(NewPolyOverFieldConst(rationalOne))
	return fNum, fDen, field.GetTopExtension(), "x", field
}

func memoKey(t *testing.T, fNum, fDen *PolyOverField, ext *Extension, baseVar string, field *DifferentialField) string {
	t.Helper()
	key, ok := algebraicCoreMemoKey(fNum, fDen, ext, baseVar, field)
	if !ok || key == "" {
		t.Fatalf("algebraicCoreMemoKey declined to key a well-formed input")
	}
	return key
}

type memoInputBuilder func(t *testing.T) (*PolyOverField, *PolyOverField, *Extension, string, *DifferentialField)

func memoKeyOf(t *testing.T, build memoInputBuilder) string {
	t.Helper()
	fNum, fDen, ext, baseVar, field := build(t)
	return memoKey(t, fNum, fDen, ext, baseVar, field)
}

// freshMemoTestResult is memoTestResult with every node newly allocated. The constructors reuse
// package-level singletons (polyOne, rationalOne, ...); the mutation tests scribble on whatever
// they are handed, so they must never be handed a singleton.
func freshMemoTestResult() *IntegrationResult {
	cp, _ := cloneIntegrationResultDeep(memoTestResult())
	return cp
}

// memoTestResult populates EVERY field of IntegrationResult (and of every nested type that has
// pointer-valued fields), so the copy/aliasing tests exercise all of them.
func memoTestResult() *IntegrationResult {
	x := NewPolyVar("x")
	y := NewPolyVar("y")
	poly := func(v string, c int64) *PolyOverField {
		return NewPolyOverFieldMonomial(v, memoRat(c, 3), 2).Add(NewPolyOverFieldVar(v)).Add(NewPolyOverFieldConst(memoRat(7, 2)))
	}
	lp := func(seed int64) LogPart {
		return LogPart{
			CoeffPoly:     poly("z", seed),
			ArgPoly:       poly("t", seed+1),
			IsArctan:      seed%2 == 0,
			RootCoeffPoly: poly("z", seed+2),
			AlgebraicCoeff: &AlgebraicNumber{
				MinimalPoly: x.Mul(x).Sub(NewPolyConst(big.NewRat(2, 1))),
				Rep:         NewPolyVar("c"),
				RootIndex:   int(seed),
			},
		}
	}
	return &IntegrationResult{
		RationalPartNum: poly("y", 5),
		RationalPartDen: NewPolyOverFieldConst(NewRationalFunc(x.Add(NewPolyConst(big.NewRat(1, 1))), polyOne)),
		LogParts:        []LogPart{lp(2), lp(3)},
		ExpLogParts:     []ExpLogPart{{LogPart: lp(4), ExpPower: -2, ExpVar: "t1"}},
		RealLogParts: []*RealLogTerm{
			{Coeff: memoRat(1, 2), Arg: NewRationalFunc(x.Add(y), polyOne)},
			nil,
		},
		ArctanParts: []*RealLogTerm{
			{Coeff: memoRat(-3, 5), Arg: NewRationalFunc(x, x.Add(NewPolyConst(big.NewRat(1, 1)))), IsArctan: true},
			{Coeff: memoRat(2, 1), Arg: NewRationalFunc(y, polyOne), IsArcsin: true},
		},
		IsElementary:           false,
		NonElementaryPart:      NewRationalFunc(x.Mul(y), x.Add(y)),
		NonElementaryReason:    "certified_non_elementary_holomorphic_remainder: test",
		NonElementarySemantics: IntegrationSemanticProvedNonElementary,
		TrigArg:                "3*x",
		VarSubstitutions:       map[string]string{"E": "exp(4*x)", "F": "log(x)"},
	}
}

// memoResultSignature is a structural, order-preserving rendering of every field of r, built from
// the key writers (which write every node field). Two results have equal signatures iff they agree
// field by field.
func memoResultSignature(r *IntegrationResult) string {
	if r == nil {
		return "<nil>"
	}
	var b strings.Builder
	pof := func(p *PolyOverField) { sigWritePolyOverField(&b, p); b.WriteByte('|') }
	rf := func(q *RationalFunc) { sigWriteRationalFunc(&b, q); b.WriteByte('|') }
	logPart := func(lp LogPart) {
		pof(lp.CoeffPoly)
		pof(lp.ArgPoly)
		pof(lp.RootCoeffPoly)
		sigWriteAlgebraicNumber(&b, lp.AlgebraicCoeff)
		b.WriteString(boolStr(lp.IsArctan))
		b.WriteByte('|')
	}
	pof(r.RationalPartNum)
	pof(r.RationalPartDen)
	b.WriteString("LP")
	for _, lp := range r.LogParts {
		logPart(lp)
	}
	b.WriteString("EL")
	for _, e := range r.ExpLogParts {
		logPart(e.LogPart)
		b.WriteString(e.ExpVar)
		b.WriteString(strconv.Itoa(e.ExpPower))
		b.WriteByte('|')
	}
	for _, group := range [][]*RealLogTerm{r.RealLogParts, r.ArctanParts} {
		b.WriteString("RT")
		for _, t := range group {
			if t == nil {
				b.WriteString("nil|")
				continue
			}
			rf(t.Coeff)
			rf(t.Arg)
			b.WriteString(boolStr(t.IsArctan) + boolStr(t.IsArcsin) + "|")
		}
	}
	b.WriteString(boolStr(r.IsElementary))
	rf(r.NonElementaryPart)
	b.WriteString(r.NonElementaryReason + "|" + string(r.NonElementarySemantics) + "|" + r.TrigArg + "|")
	keys := make([]string, 0, len(r.VarSubstitutions))
	for k := range r.VarSubstitutions {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	for _, k := range keys {
		b.WriteString(k + "=" + r.VarSubstitutions[k] + ";")
	}
	return b.String()
}

func boolStr(v bool) string {
	if v {
		return "T"
	}
	return "F"
}

// scribbleOnResult mutates every reachable node of r IN PLACE, the way a careless consumer (or a
// future in-place simplifier) could: scalar fields, slice contents and lengths, map entries, node
// fields of every polynomial chain, and the big.Rat values themselves.
func scribbleOnResult(r *IntegrationResult) {
	r.IsElementary = !r.IsElementary
	r.TrigArg = "scribbled"
	r.NonElementaryReason = "scribbled"
	r.NonElementarySemantics = ""
	scribblePoly := func(p *PolyOverField) {
		if p == nil {
			return
		}
		p.Var = "scribbled"
		if p.Head != nil {
			p.Head.Exp = 99
			scribbleRF(p.Head.Coeff)
		}
		scribbleRF(p.Const)
	}
	scribblePoly(r.RationalPartNum)
	scribblePoly(r.RationalPartDen)
	for i := range r.LogParts {
		lp := &r.LogParts[i]
		scribblePoly(lp.CoeffPoly)
		scribblePoly(lp.ArgPoly)
		scribblePoly(lp.RootCoeffPoly)
		if lp.AlgebraicCoeff != nil {
			lp.AlgebraicCoeff.RootIndex = 99
			scribbleMV(lp.AlgebraicCoeff.Rep)
			scribbleMV(lp.AlgebraicCoeff.MinimalPoly)
		}
		lp.IsArctan = !lp.IsArctan
	}
	for i := range r.ExpLogParts {
		e := &r.ExpLogParts[i]
		e.ExpPower = 99
		e.ExpVar = "scribbled"
		scribblePoly(e.LogPart.CoeffPoly)
		scribblePoly(e.LogPart.ArgPoly)
		scribblePoly(e.LogPart.RootCoeffPoly)
		if e.LogPart.AlgebraicCoeff != nil {
			scribbleMV(e.LogPart.AlgebraicCoeff.Rep)
		}
	}
	for _, group := range [][]*RealLogTerm{r.RealLogParts, r.ArctanParts} {
		for _, t := range group {
			if t == nil {
				continue
			}
			scribbleRF(t.Coeff)
			scribbleRF(t.Arg)
			t.IsArctan = !t.IsArctan
			t.IsArcsin = !t.IsArcsin
			t.Coeff, t.Arg = t.Arg, nil
		}
	}
	scribbleRF(r.NonElementaryPart)
	for k := range r.VarSubstitutions {
		r.VarSubstitutions[k] = "scribbled"
	}
	r.VarSubstitutions["extra"] = "scribbled"
	r.LogParts = append(r.LogParts[:0], LogPart{})
	r.RealLogParts = nil
	r.ArctanParts = r.ArctanParts[:0]
}

func scribbleRF(q *RationalFunc) {
	if q == nil {
		return
	}
	scribbleMV(q.Num)
	scribbleMV(q.Den)
}

func scribbleMV(p *PolyMV) {
	if p == nil {
		return
	}
	if p.Const != nil {
		p.Const.SetInt64(777) // the big.Rat value itself
	}
	p.Var = "scribbled"
	if p.Head != nil {
		p.Head.Exp = 99
		scribbleMV(p.Head.Coeff)
	}
}

// --- key sensitivity (e) --------------------------------------------------------------------

func TestAlgebraicCoreMemoKey_StableAcrossRebuiltEqualInputs(t *testing.T) {
	a := memoKeyOf(t, memoTestInputs)
	b := memoKeyOf(t, memoTestInputs)
	if a != b {
		t.Fatalf("equal inputs built twice gave different keys:\n%s\n%s", a, b)
	}
	// The request context and the tracer are not part of the integrator's mathematical input.
	fNum, fDen, ext, baseVar, field := memoTestInputs(t)
	field.routeWork = newIntegrationRouteWork()
	if got := memoKey(t, fNum, fDen, ext, baseVar, field); got != a {
		t.Fatalf("attaching a request context changed the key")
	}
	// A ConstantVars entry that is false is the same presentation as an absent one.
	field.DerivOp.ConstantVars = map[string]bool{"p": false}
	if got := memoKey(t, fNum, fDen, ext, baseVar, field); got != a {
		t.Fatalf("a false ConstantVars entry changed the key")
	}
}

func TestAlgebraicCoreMemoKey_DistinguishesEveryInput(t *testing.T) {
	baseKey := memoKeyOf(t, memoTestInputs)

	sqrt2 := func(rootIdx int, minPolyConst int64, repVar string) *AlgebraicNumber {
		c := NewPolyVar("c")
		return &AlgebraicNumber{
			MinimalPoly: c.Mul(c).Sub(NewPolyConst(big.NewRat(minPolyConst, 1))),
			Rep:         NewPolyVar(repVar),
			RootIndex:   rootIdx,
		}
	}
	withConst := func(an *AlgebraicNumber, constVar string) func(f *DifferentialField) {
		return func(f *DifferentialField) {
			f.ConstField = &ConstantFieldSpec{AlgebraicConstants: []*AlgebraicNumber{an}, ConstVar: constVar}
		}
	}

	type variant struct {
		name  string
		build memoInputBuilder
	}
	mutateField := func(mut func(f *DifferentialField)) memoInputBuilder {
		return func(t *testing.T) (*PolyOverField, *PolyOverField, *Extension, string, *DifferentialField) {
			fNum, fDen, ext, bv, f := memoTestInputs(t)
			mut(f)
			return fNum, fDen, ext, bv, f
		}
	}
	variants := []variant{
		{"fDen differs only in the constant term", func(t *testing.T) (*PolyOverField, *PolyOverField, *Extension, string, *DifferentialField) {
			fNum, _, ext, bv, f := memoTestInputs(t)
			return fNum, NewPolyOverFieldVar("x").Add(NewPolyOverFieldConst(memoRat(2, 1))), ext, bv, f
		}},
		{"fDen differs only in a rational coefficient", func(t *testing.T) (*PolyOverField, *PolyOverField, *Extension, string, *DifferentialField) {
			fNum, _, ext, bv, f := memoTestInputs(t)
			return fNum, NewPolyOverFieldVar("x").Add(NewPolyOverFieldConst(memoRat(1, 2))), ext, bv, f
		}},
		{"fNum differs", func(t *testing.T) (*PolyOverField, *PolyOverField, *Extension, string, *DifferentialField) {
			_, fDen, ext, bv, f := memoTestInputs(t)
			return NewPolyOverFieldConst(memoRat(3, 1)), fDen, ext, bv, f
		}},
		{"base variable differs", func(t *testing.T) (*PolyOverField, *PolyOverField, *Extension, string, *DifferentialField) {
			fNum, fDen, ext, _, f := memoTestInputs(t)
			return fNum, fDen, ext, "t", f
		}},
		{"minimal polynomial differs", func(t *testing.T) (*PolyOverField, *PolyOverField, *Extension, string, *DifferentialField) {
			fNum, fDen, ext, bv, f := memoTestInputs(t)
			ext2 := *ext
			ext2.MinimalPoly = ext.MinimalPoly.Sub(NewPolyOverFieldConst(rationalOne))
			return fNum, fDen, &ext2, bv, f
		}},
		{"extension variable differs", func(t *testing.T) (*PolyOverField, *PolyOverField, *Extension, string, *DifferentialField) {
			fNum, fDen, ext, bv, f := memoTestInputs(t)
			ext2 := *ext
			ext2.Var = "w"
			return fNum, fDen, &ext2, bv, f
		}},
		{"derivation: D(x) differs", mutateField(func(f *DifferentialField) { f.DerivOp.VarDeriv["x"] = memoRat(2, 1) })},
		{"derivation: D(y) differs", mutateField(func(f *DifferentialField) { f.DerivOp.VarDeriv["y"] = memoRat(5, 1) })},
		{"derivation: an extra variable with D = 0", mutateField(func(f *DifferentialField) { f.DerivOp.VarDeriv["a"] = rationalZero })},
		{"derivation: a symbolic parameter (ConstantVars)", mutateField(func(f *DifferentialField) {
			f.DerivOp.ConstantVars = map[string]bool{"a": true}
		})},
		{"canonical-arithmetic flag", mutateField(func(f *DifferentialField) { f.CanonicalConstantArithmetic = true })},
		// Not mathematical, but the algebraic bridge's genus-0 restore reads it, so the two calls
		// return different results (Ferratica-v33p).
		{"top-level request flag", mutateField(func(f *DifferentialField) { f.TopLevelRequest = true })},
		{"second-presentation flag", mutateField(func(f *DifferentialField) { f.secondPresentation = true })},
		{"constant field: a nil ConstField vs an empty spec", mutateField(func(f *DifferentialField) { f.ConstField = &ConstantFieldSpec{} })},
		{"constant field: an algebraic constant sqrt(2)", mutateField(withConst(sqrt2(0, 2, "c"), "c"))},
		{"constant field: the same constant, other root index", mutateField(withConst(sqrt2(1, 2, "c"), "c"))},
		{"constant field: other minimal polynomial (sqrt(3))", mutateField(withConst(sqrt2(0, 3, "c"), "c"))},
		{"constant field: other representation", mutateField(withConst(sqrt2(0, 2, "d"), "c"))},
		{"constant field: other ConstVar", mutateField(withConst(sqrt2(0, 2, "c"), "k"))},
		{"constant field: a CombinedMinPoly", mutateField(func(f *DifferentialField) {
			f.ConstField = &ConstantFieldSpec{CombinedMinPoly: NewPolyVar("c"), ConstVar: "c"}
		})},
		{"tower: an extra log generator", mutateField(func(f *DifferentialField) {
			f.Extensions = append([]*Extension{{Var: "L", Type: ExtensionLog, Operand: NewRationalFunc(NewPolyVar("x"), polyOne), Deriv: NewRationalFunc(polyOne, NewPolyVar("x"))}}, f.Extensions...)
		})},
		{"tower: a generator's type differs", mutateField(func(f *DifferentialField) {
			e := *f.Extensions[0]
			e.Type = ExtensionPrimitive
			f.Extensions = []*Extension{&e}
		})},
		{"tower: a generator's derivative field differs", mutateField(func(f *DifferentialField) {
			e := *f.Extensions[0]
			e.Deriv = memoRat(9, 1)
			f.Extensions = []*Extension{&e}
		})},
		{"field base variable differs", mutateField(func(f *DifferentialField) { f.BaseVar = "t" })},
	}
	seen := map[string]string{baseKey: "base"}
	for _, v := range variants {
		k := memoKeyOf(t, v.build)
		if prev, dup := seen[k]; dup {
			t.Errorf("variant %q has the same key as %q: the key is too coarse (a memo hit would return another input's result)", v.name, prev)
		}
		seen[k] = v.name
	}
}

// Names that contain the key's own delimiters must not be able to alias another presentation.
func TestAlgebraicCoreMemoKey_NamesCannotAliasDelimiters(t *testing.T) {
	fNum, fDen, ext, bv, f1 := memoTestInputs(t)
	f1.DerivOp.ConstantVars = map[string]bool{"a;b": true}
	_, _, _, _, f2 := memoTestInputs(t)
	f2.DerivOp.ConstantVars = map[string]bool{"a": true, "b": true}
	k1 := memoKey(t, fNum, fDen, ext, bv, f1)
	k2 := memoKey(t, fNum, fDen, ext, bv, f2)
	if k1 == k2 {
		t.Fatalf("parameter names {\"a;b\"} and {\"a\",\"b\"} share a key")
	}
	_, _, _, _, f3 := memoTestInputs(t)
	f3.DerivOp.VarDeriv[`q"=R(`] = rationalOne
	_, _, _, _, f4 := memoTestInputs(t)
	if memoKey(t, fNum, fDen, ext, bv, f3) == memoKey(t, fNum, fDen, ext, bv, f4) {
		t.Fatalf("a variable named with quote/paren characters aliased the plain presentation")
	}
}

func TestAlgebraicCoreMemoKey_DeclinesWhatItCannotModel(t *testing.T) {
	fNum, fDen, ext, bv, f := memoTestInputs(t)
	if _, ok := algebraicCoreMemoKey(fNum, fDen, nil, bv, f); ok {
		t.Errorf("nil extension was keyed")
	}
	if _, ok := algebraicCoreMemoKey(fNum, fDen, &Extension{Var: "y"}, bv, f); ok {
		t.Errorf("extension without a minimal polynomial was keyed")
	}
	if _, ok := algebraicCoreMemoKey(fNum, fDen, ext, bv, nil); ok {
		t.Errorf("nil field was keyed")
	}
}

// --- the memo itself ------------------------------------------------------------------------

func memoRunner(res func() *IntegrationResult, err error, calls *int32) func() (*IntegrationResult, []recordedTraceEvent, error) {
	return func() (*IntegrationResult, []recordedTraceEvent, error) {
		atomic.AddInt32(calls, 1)
		if res == nil {
			return nil, nil, err
		}
		return res(), nil, err
	}
}

func TestAlgebraicCoreOnce_RunsOncePerRequestAndKey(t *testing.T) {
	w := newIntegrationRouteWork()
	var calls int32
	run := memoRunner(freshMemoTestResult, nil, &calls)
	for i := 0; i < 4; i++ {
		_, _, hit, err := w.algebraicCoreOnce("k1", run)
		if err != nil {
			t.Fatal(err)
		}
		if hit != (i > 0) {
			t.Fatalf("call %d: hit=%v", i, hit)
		}
	}
	if calls != 1 {
		t.Fatalf("integrator ran %d times for one key, want 1", calls)
	}
	// A different key is a different input.
	if _, _, hit, _ := w.algebraicCoreOnce("k2", run); hit || calls != 2 {
		t.Fatalf("a different key hit the memo (hit=%v calls=%d)", hit, calls)
	}
	if runs, hits := w.algebraicCoreTraffic(); runs != 2 || hits != 3 {
		t.Fatalf("traffic runs=%d hits=%d, want 2 and 3", runs, hits)
	}
}

// (c) Isolation: the memo is request-local. Two requests are two integrationRouteWork values.
func TestAlgebraicCoreOnce_RequestsDoNotShareTheMemo(t *testing.T) {
	var calls int32
	run := memoRunner(freshMemoTestResult, nil, &calls)
	w1, w2 := newIntegrationRouteWork(), newIntegrationRouteWork()
	if _, _, hit, _ := w1.algebraicCoreOnce("k", run); hit {
		t.Fatal("first call hit")
	}
	if _, _, hit, _ := w2.algebraicCoreOnce("k", run); hit {
		t.Fatal("a second request hit the first request's memo")
	}
	if calls != 2 {
		t.Fatalf("calls=%d, want 2 (one per request)", calls)
	}
	// Nil receiver and empty key never memoize.
	var nilWork *integrationRouteWork
	nilWork.algebraicCoreOnce("k", run)
	nilWork.algebraicCoreOnce("k", run)
	w1.algebraicCoreOnce("", run)
	w1.algebraicCoreOnce("", run)
	if calls != 6 {
		t.Fatalf("calls=%d, want 6: a nil work or an empty key must run the integrator every time", calls)
	}
}

// (d) Mutation safety: a hit is a copy, the stored value is pristine, and what the first caller
// received (the integrator's own object) is not the stored value either.
func TestAlgebraicCoreOnce_MutatingAnyReturnedResultNeverChangesTheMemo(t *testing.T) {
	want := memoResultSignature(memoTestResult())
	w := newIntegrationRouteWork()
	var calls int32
	run := memoRunner(freshMemoTestResult, nil, &calls)

	first, _, hit, _ := w.algebraicCoreOnce("k", run)
	if hit {
		t.Fatal("first call hit")
	}
	if got := memoResultSignature(first); got != want {
		t.Fatalf("the integrator's own result is not the fixture")
	}
	scribbleOnResult(first) // what Rioboo and Integrate's callers do to the object they receive

	for i := 0; i < 3; i++ {
		got, _, hit, _ := w.algebraicCoreOnce("k", run)
		if !hit {
			t.Fatalf("call %d missed", i)
		}
		if sig := memoResultSignature(got); sig != want {
			t.Fatalf("hit %d does not return the pristine value:\n got %s\nwant %s", i, sig, want)
		}
		if got == first {
			t.Fatalf("hit %d returned the first caller's object", i)
		}
		scribbleOnResult(got)
	}
	if calls != 1 {
		t.Fatalf("integrator ran %d times", calls)
	}
}

// The deep copy shares no pointer, slice or map with the original: walk both object graphs by
// reflection and require the sets of reachable addresses to be disjoint.
func TestCloneIntegrationResultDeep_SharesNoMemoryWithTheOriginal(t *testing.T) {
	orig := memoTestResult()
	cp, ok := cloneIntegrationResultDeep(orig)
	if !ok {
		t.Fatal("the fixture was declared uncopyable")
	}
	if memoResultSignature(orig) != memoResultSignature(cp) {
		t.Fatalf("copy differs from the original:\n%s\n%s", memoResultSignature(orig), memoResultSignature(cp))
	}
	a := reachableAddresses(reflect.ValueOf(orig))
	b := reachableAddresses(reflect.ValueOf(cp))
	if len(a) < 40 {
		t.Fatalf("the walker only found %d addresses in the fixture; it is not exercising the graph", len(a))
	}
	shared := 0
	for addr, what := range b {
		if _, dup := a[addr]; dup {
			shared++
			t.Errorf("the copy aliases the original at %#x (%s)", addr, what)
		}
	}
	if shared > 0 {
		t.Fatalf("%d aliased addresses", shared)
	}
}

func reachableAddresses(root reflect.Value) map[uintptr]string {
	out := map[uintptr]string{}
	var walk func(v reflect.Value)
	walk = func(v reflect.Value) {
		switch v.Kind() {
		case reflect.Ptr:
			if v.IsNil() {
				return
			}
			if _, seen := out[v.Pointer()]; seen {
				return
			}
			out[v.Pointer()] = "*" + v.Type().Elem().String()
			walk(v.Elem())
		case reflect.Slice:
			if v.IsNil() || v.Len() == 0 {
				return
			}
			out[v.Pointer()] = "[]" + v.Type().Elem().String()
			for i := 0; i < v.Len(); i++ {
				walk(v.Index(i))
			}
		case reflect.Map:
			if v.IsNil() {
				return
			}
			out[v.Pointer()] = v.Type().String()
			it := v.MapRange()
			for it.Next() {
				walk(it.Value())
			}
		case reflect.Struct:
			for i := 0; i < v.NumField(); i++ {
				walk(v.Field(i))
			}
		case reflect.Interface:
			if !v.IsNil() {
				walk(v.Elem())
			}
		}
	}
	walk(root)
	return out
}

// A new field on any type the copy walks must force a decision here, not be silently shared.
func TestCloneIntegrationResultDeep_EveryFieldIsHandled(t *testing.T) {
	cases := []struct {
		typ  reflect.Type
		want []string
	}{
		{reflect.TypeOf(IntegrationResult{}), []string{
			"RationalPartNum", "RationalPartDen", "LogParts", "ExpLogParts", "RealLogParts", "ArctanParts",
			"IsElementary", "NonElementaryPart", "NonElementaryReason", "NonElementaryCertificate", "NonElementarySemantics",
			"NonElementaryByMixedLogCase", "TrigArg",
			"CertifiedInFunctionField", "VarSubstitutions", "WorkingNum", "WorkingDen", "WorkingField", "residueCriterionProof",
		}},
		{reflect.TypeOf(LogPart{}), []string{"CoeffPoly", "ArgPoly", "IsArctan", "RootCoeffPoly", "ExplicitQuadratic", "AlgebraicCoeff",
			"ExplicitRootPair", "ExplicitRootPairConstantNorm"}},
		{reflect.TypeOf(ExpLogPart{}), []string{"LogPart", "ExpPower", "ExpVar"}},
		{reflect.TypeOf(RealLogTerm{}), []string{"Coeff", "Arg", "IsArctan", "IsArcsin"}},
		{reflect.TypeOf(AlgebraicNumber{}), []string{"MinimalPoly", "Rep", "RootIndex"}},
		{reflect.TypeOf(PolyMV{}), []string{"Var", "Head", "Const"}},
		{reflect.TypeOf(TermMV{}), []string{"Coeff", "Exp", "Next"}},
		{reflect.TypeOf(RationalFunc{}), []string{"Num", "Den", "reduced"}},
		{reflect.TypeOf(PolyOverField{}), []string{"Var", "Head", "Const"}},
		{reflect.TypeOf(TermOverField{}), []string{"Coeff", "Exp", "Next"}},
		// The key writers must also see every field of the field and its parts.
		{reflect.TypeOf(DifferentialField{}), []string{"BaseVar", "Extensions", "DerivOp", "ConstField", "FreeParameters", "CanonicalConstantArithmetic", "AdjoinDependentPrimitivesForZeroTest", "TopLevelRequest", "routeWork", "steps", "faithful", "radicalReading", "secondPresentation"}},
		{reflect.TypeOf(Extension{}), []string{"Var", "Type", "Operand", "Deriv", "MinimalPoly", "OpenDerivative"}},
		{reflect.TypeOf(ConstantFieldSpec{}), []string{"AlgebraicConstants", "CombinedMinPoly", "ConstVar"}},
		{reflect.TypeOf(DiffOperator{}), []string{"VarDeriv", "ConstantVars"}},
	}
	for _, c := range cases {
		var got []string
		for i := 0; i < c.typ.NumField(); i++ {
			got = append(got, c.typ.Field(i).Name)
		}
		if !reflect.DeepEqual(got, c.want) {
			t.Errorf("%s fields are now %v (were %v): update cloneIntegrationResultDeep / algebraicCoreMemoKey (algebraic_core_memo.go) to handle the change, then update this list",
				c.typ.Name(), got, c.want)
		}
	}
}

func TestCloneIntegrationResultDeep_NilAndWorkingData(t *testing.T) {
	if cp, ok := cloneIntegrationResultDeep(nil); cp != nil || !ok {
		t.Errorf("nil result: got (%v, %v)", cp, ok)
	}
	r := memoTestResult()
	r.WorkingNum = NewPolyOverFieldConst(rationalOne)
	if _, ok := cloneIntegrationResultDeep(r); ok {
		t.Errorf("a result carrying Working* data must not be copied (it would be memoized)")
	}
	w := newIntegrationRouteWork()
	var calls int32
	run := memoRunner(func() *IntegrationResult { return r }, nil, &calls)
	w.algebraicCoreOnce("k", run)
	if _, _, hit, _ := w.algebraicCoreOnce("k", run); hit || calls != 2 {
		t.Errorf("a result with Working* data was memoized (hit=%v calls=%d)", hit, calls)
	}
}

func TestAlgebraicCoreOnce_ErrorsAreValuesAndNilResultsAreMemoized(t *testing.T) {
	w := newIntegrationRouteWork()
	sentinel := errors.New("declined")
	var calls int32
	run := memoRunner(nil, sentinel, &calls)
	for i := 0; i < 3; i++ {
		res, _, _, err := w.algebraicCoreOnce("e", run)
		if res != nil || !errors.Is(err, sentinel) {
			t.Fatalf("call %d: (%v, %v)", i, res, err)
		}
	}
	if calls != 1 {
		t.Fatalf("a deterministic decline ran %d times", calls)
	}
}

func TestAlgebraicCoreOnce_EntryCap(t *testing.T) {
	w := newIntegrationRouteWork()
	var calls int32
	run := memoRunner(freshMemoTestResult, nil, &calls)
	for i := 0; i < algebraicCoreMemoMaxEntries+5; i++ {
		w.algebraicCoreOnce(strings.Repeat("k", i+1), run)
	}
	if w.algebraicCoreEntries() != algebraicCoreMemoMaxEntries {
		t.Fatalf("memo holds %d entries, cap %d", w.algebraicCoreEntries(), algebraicCoreMemoMaxEntries)
	}
	before := calls
	w.algebraicCoreOnce(strings.Repeat("k", algebraicCoreMemoMaxEntries+5), run) // beyond the cap: runs again
	if calls != before+1 {
		t.Fatalf("a key beyond the cap should run the integrator again")
	}
}

// -race: concurrent first calls and hits with every caller mutating what it receives.
func TestAlgebraicCoreOnce_ConcurrentCallersGetPrivateCopies(t *testing.T) {
	want := memoResultSignature(memoTestResult())
	w := newIntegrationRouteWork()
	var calls int32
	run := memoRunner(freshMemoTestResult, nil, &calls)
	var wg sync.WaitGroup
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 20; i++ {
				res, _, _, _ := w.algebraicCoreOnce("k", run)
				if memoResultSignature(res) != want {
					t.Errorf("a caller received a corrupted result")
					return
				}
				scribbleOnResult(res)
			}
		}()
	}
	wg.Wait()
	if res, _, hit, _ := w.algebraicCoreOnce("k", run); !hit || memoResultSignature(res) != want {
		t.Fatalf("the stored value was corrupted by concurrent callers (hit=%v)", hit)
	}
}

// --- through integrateAlgebraicWrapper ------------------------------------------------------

// stubAlgebraicIntegrator registers an integrator that counts its calls and returns a result with
// log parts (so the wrapper's in-place Rioboo step has something to mutate). It restores the real
// one when the test ends.
func stubAlgebraicIntegrator(t *testing.T, calls *int32, observe func(tr Tracer)) {
	t.Helper()
	prev := getAlgebraicIntegrator()
	t.Cleanup(func() { RegisterAlgebraicIntegrator(prev) })
	RegisterAlgebraicIntegrator(func(fNum, fDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
		atomic.AddInt32(calls, 1)
		if observe != nil {
			observe(tracer)
		}
		return &IntegrationResult{
			RationalPartNum: NewPolyOverFieldZero(),
			RationalPartDen: NewPolyOverFieldConst(rationalOne),
			LogParts: []LogPart{
				{CoeffPoly: NewPolyOverFieldConst(rationalOne), ArgPoly: NewPolyOverFieldVar(baseVar)},
			},
			IsElementary: true,
		}, nil
	})
}

func TestIntegrateAlgebraicWrapper_ReusesAnIdenticalCallWithinOneRequest(t *testing.T) {
	var calls int32
	stubAlgebraicIntegrator(t, &calls, nil)

	run := func(work *integrationRouteWork, denConst int64) (*IntegrationResult, error) {
		fNum, _, ext, _, field := memoTestInputs(t)
		fDen := NewPolyOverFieldVar("x").Add(NewPolyOverFieldConst(memoRat(denConst, 1)))
		field.routeWork = work
		return integrateAlgebraicWrapper(fNum, fDen, ext, field, NoOpTracer{})
	}

	// Without a request context (direct library call) nothing is memoized.
	run(nil, 1)
	run(nil, 1)
	if calls != 2 {
		t.Fatalf("without a request context the integrator ran %d times, want 2", calls)
	}

	calls = 0
	w := newIntegrationRouteWork()
	r1, err1 := run(w, 1)
	r2, err2 := run(w, 1)
	if err1 != nil || err2 != nil {
		t.Fatalf("errors: %v %v", err1, err2)
	}
	if calls != 1 {
		t.Fatalf("the integrator ran %d times for two identical calls in one request, want 1", calls)
	}
	if r1 == r2 {
		t.Fatalf("the hit returned the first caller's result object")
	}
	if memoResultSignature(r1) != memoResultSignature(r2) {
		t.Fatalf("hit and miss disagree after the wrapper's Rioboo step:\n%s\n%s", memoResultSignature(r1), memoResultSignature(r2))
	}
	// A different integrand in the same request is a different input.
	run(w, 2)
	if calls != 2 {
		t.Fatalf("a different fDen was served from the memo (calls=%d)", calls)
	}
	// Another request recomputes.
	run(newIntegrationRouteWork(), 1)
	if calls != 3 {
		t.Fatalf("a second request shared the first request's memo (calls=%d)", calls)
	}
	if runs, hits := w.algebraicCoreTraffic(); runs != 2 || hits != 1 {
		t.Fatalf("request traffic runs=%d hits=%d, want 2 and 1", runs, hits)
	}
}

// A hit must not hide the earlier run's steps from a tracer that wants them, must say they were
// reused, and must not hand a quiet tracer's integrator a wrapper (the integrator skips
// diagnostics for exactly NoOpTracer).
func TestIntegrateAlgebraicWrapper_TraceOnReuse(t *testing.T) {
	var calls int32
	var sawQuiet []bool
	stubAlgebraicIntegrator(t, &calls, func(tr Tracer) {
		_, quiet := tr.(NoOpTracer)
		sawQuiet = append(sawQuiet, quiet)
		tr.PushSection("Stub Trager")
		tr.AddStep("Certified verdict", "stub", "Delta = 1")
		tr.PopSection()
	})
	w := newIntegrationRouteWork()
	call := func(tr Tracer) {
		fNum, fDen, ext, _, field := memoTestInputs(t)
		field.routeWork = w
		if _, err := integrateAlgebraicWrapper(fNum, fDen, ext, field, tr); err != nil {
			t.Fatal(err)
		}
	}
	first := NewStructuredTracer("x")
	call(first)
	second := NewStructuredTracer("x")
	call(second)
	if calls != 1 {
		t.Fatalf("calls=%d, want 1", calls)
	}
	if len(sawQuiet) != 1 || sawQuiet[0] {
		t.Fatalf("the integrator must see the caller's loud tracer (through the recorder), saw quiet=%v", sawQuiet)
	}
	var titles []string
	for _, e := range second.Entries() {
		titles = append(titles, string(e.Type)+":"+e.Title)
	}
	want := []string{
		"section_start:Algebraic core (reused)",
		"step:Algebraic core reused",
		"section_start:Stub Trager",
		"step:Certified verdict",
		"section_end:Stub Trager",
		"section_end:Algebraic core (reused)",
	}
	if !reflect.DeepEqual(titles, want) {
		t.Fatalf("replayed trace:\n got %v\nwant %v", titles, want)
	}
	for _, e := range second.Entries() {
		if e.Title == "Algebraic core reused" && !strings.Contains(e.Description, "NOT run again") {
			t.Errorf("the reuse step must say the algorithm was not run again: %q", e.Description)
		}
	}
	// The first (real) run's own trace is unchanged: the stub's section, with no reuse note.
	for _, e := range first.Entries() {
		if strings.Contains(e.Title, "reused") {
			t.Errorf("the first run's trace mentions reuse: %q", e.Title)
		}
	}
	// A quiet caller is passed through untouched: NoOpTracer in, NoOpTracer seen, nothing recorded.
	w2 := newIntegrationRouteWork()
	w = w2
	sawQuiet = nil
	call(NoOpTracer{})
	call(NoOpTracer{})
	if len(sawQuiet) != 1 || !sawQuiet[0] {
		t.Fatalf("a quiet tracer must reach the integrator unwrapped, saw quiet=%v", sawQuiet)
	}
}

func TestReplayAlgebraicCoreTrace_UnbalancedRecordingCannotUnbalanceTheTracer(t *testing.T) {
	tr := NewStructuredTracer("x")
	replayAlgebraicCoreTrace(tr, []recordedTraceEvent{
		{kind: recordedTracePop},                 // nothing open: dropped
		{kind: recordedTracePush, title: "open"}, // never closed: closed by the replay
		{kind: recordedTraceStep, title: "inside"},
	})
	depth := 0
	for _, e := range tr.Entries() {
		switch e.Type {
		case IntegrationTraceSectionStart:
			depth++
		case IntegrationTraceSectionEnd:
			depth--
		}
		if depth < 0 {
			t.Fatalf("the replay popped a section it never opened")
		}
	}
	if depth != 0 {
		t.Fatalf("the replay left %d sections open", depth)
	}
}
