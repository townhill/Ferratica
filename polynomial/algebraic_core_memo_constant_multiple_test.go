package polynomial

import (
	"errors"
	"reflect"
	"strings"
	"sync/atomic"
	"testing"
)

// Ferratica-o56w9. Inside one request the exact core and the string cascade can hand the
// algebraic integrator the same integrand up to a constant factor: on RUBI 1.2.2.5 line 13 each term
// c_k*x^k*(a+c*x^4)^(-1/2)/(d^2-e^2*x^4)^3 reached it once with c_k in the numerator and once with
// -e^6, and both runs declined (8-28 s each). callAlgebraicIntegrator reuses a memoized DECLINE for
// an input whose numerator is lambda times the memoized one, lambda a constant of the derivation,
// with everything else identical, multiplying its rational and non-elementary parts by lambda.
// Nothing else is reused across a factor: a proof, an answer and an error all run again.

// stubAlgebraicIntegratorWith registers an integrator that counts its calls and returns build's
// outcome for the integrand it is handed.
func stubAlgebraicIntegratorWith(t *testing.T, calls *int32, observe func(tr Tracer), build func(fNum, fDen *PolyOverField) (*IntegrationResult, error)) {
	t.Helper()
	prev := getAlgebraicIntegrator()
	t.Cleanup(func() { RegisterAlgebraicIntegrator(prev) })
	RegisterAlgebraicIntegrator(func(fNum, fDen, minimalPoly *PolyOverField, baseVar, extVar string, D *DiffOperator, field *DifferentialField, tracer Tracer) (*IntegrationResult, error) {
		atomic.AddInt32(calls, 1)
		if observe != nil {
			observe(tracer)
		}
		return build(fNum, fDen)
	})
}

// bareDecline is what the algebraic integrator returns when it decides nothing: not elementary,
// no reason, no certificate, the integrand left as the non-elementary part.
func bareDecline(fNum, fDen *PolyOverField) (*IntegrationResult, error) {
	rf, err := polyOverFieldFracToRationalFuncMultivariate(fNum, fDen)
	if err != nil {
		return nil, err
	}
	return &IntegrationResult{IsElementary: false, NonElementaryPart: rf}, nil
}

// cmPoly is p1*y + p0 over the memo fixture's field y^3 = x, with coefficients in Q(a, x).
func cmPoly(p1, p0 *RationalFunc) *PolyOverField {
	return NewPolyOverFieldMonomial("y", p1, 1).Add(NewPolyOverFieldConst(p0))
}

func cmVar(name string) *RationalFunc { return NewRationalFunc(NewPolyVar(name), polyOne) }

// cmRun integrates num/(x + denConst) over y^3 = x through integrateAlgebraicWrapper in request w.
func cmRun(t *testing.T, w *integrationRouteWork, num *PolyOverField, denConst int64, tr Tracer) (*IntegrationResult, error) {
	t.Helper()
	_, _, ext, _, field := memoTestInputs(t)
	field.routeWork = w
	fDen := NewPolyOverFieldVar("x").Add(NewPolyOverFieldConst(memoRat(denConst, 1)))
	return integrateAlgebraicWrapper(num, fDen, ext, field, tr)
}

func TestCallAlgebraicIntegrator_ReusesADeclineForAConstantMultiple(t *testing.T) {
	var calls int32
	stubAlgebraicIntegratorWith(t, &calls, nil, bareDecline)
	a := cmVar("a")
	w := newIntegrationRouteWork()

	first, err := cmRun(t, w, cmPoly(rationalOne, rationalOne), 1, NoOpTracer{}) // y + 1
	if err != nil || first == nil {
		t.Fatalf("first call: %v %v", first, err)
	}
	cases := []struct {
		name   string
		num    *PolyOverField
		factor *RationalFunc
	}{
		{"a parameter", cmPoly(a, a), a},
		{"a rational number", cmPoly(memoRat(-3, 2), memoRat(-3, 2)), memoRat(-3, 2)},
		{"a quotient of parameters", cmPoly(a.Div(cmVar("b")), a.Div(cmVar("b"))), a.Div(cmVar("b"))},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			before := atomic.LoadInt32(&calls)
			got, err := cmRun(t, w, tc.num, 1, NoOpTracer{})
			if err != nil {
				t.Fatal(err)
			}
			if atomic.LoadInt32(&calls) != before {
				t.Fatalf("the integrator ran again on a constant multiple of a declined integrand")
			}
			if got == nil || got.IsElementary || got.NonElementaryReason != "" || got.NonElementaryCertificate != nil {
				t.Fatalf("the reuse is not a bare decline: %+v", got)
			}
			want := first.NonElementaryPart.Mul(tc.factor)
			if got.NonElementaryPart == nil || !got.NonElementaryPart.Sub(want).IsZero() {
				t.Fatalf("non-elementary part %v, want %v (the earlier part times the factor)", got.NonElementaryPart, want)
			}
		})
	}
	if runs, hits := w.algebraicCoreTraffic(); runs != 1 || hits != len(cases) {
		t.Fatalf("traffic runs=%d hits=%d, want 1 and %d", runs, hits, len(cases))
	}
}

// A decline that carries Hermite reduction's rational part (int f = R + int g, g undecided) is linear
// in f: both parts are multiplied by the factor (RUBI 4.6.3 line 506, a tanh^4 image, carried one).
func TestCallAlgebraicIntegrator_ScalesTheRationalPartOfAReusedDecline(t *testing.T) {
	var calls int32
	stubAlgebraicIntegratorWith(t, &calls, nil, func(fNum, fDen *PolyOverField) (*IntegrationResult, error) {
		r, err := bareDecline(fNum, fDen)
		if err == nil {
			// R = fNum/(x + 7): any rational part proportional to the integrand's numerator.
			r.RationalPartNum = fNum
			r.RationalPartDen = NewPolyOverFieldVar("x").Add(NewPolyOverFieldConst(memoRat(7, 1)))
		}
		return r, err
	})
	w := newIntegrationRouteWork()
	a := cmVar("a")
	first, err := cmRun(t, w, cmPoly(rationalOne, rationalOne), 1, NoOpTracer{})
	if err != nil {
		t.Fatal(err)
	}
	got, err := cmRun(t, w, cmPoly(a, a), 1, NoOpTracer{})
	if err != nil {
		t.Fatal(err)
	}
	if calls != 1 {
		t.Fatalf("calls=%d, want 1", calls)
	}
	wantNum := NewPolyOverFieldConst(a).Mul(first.RationalPartNum)
	if got.RationalPartNum == nil || !got.RationalPartNum.Sub(wantNum).IsZero() {
		t.Fatalf("rational part numerator %v, want %v", got.RationalPartNum, wantNum)
	}
	if got.RationalPartDen == nil || !got.RationalPartDen.Sub(first.RationalPartDen).IsZero() {
		t.Fatalf("rational part denominator %v, want %v", got.RationalPartDen, first.RationalPartDen)
	}
	if want := first.NonElementaryPart.Mul(a); !got.NonElementaryPart.Sub(want).IsZero() {
		t.Fatalf("non-elementary part %v, want %v", got.NonElementaryPart, want)
	}
	if got.IsElementary || got.NonElementaryReason != "" {
		t.Fatalf("the reuse is not a decline: %+v", got)
	}
}

func TestCallAlgebraicIntegrator_RunsWhenTheFactorIsNotAConstant(t *testing.T) {
	var calls int32
	stubAlgebraicIntegratorWith(t, &calls, nil, bareDecline)
	x, a := cmVar("x"), cmVar("a")
	w := newIntegrationRouteWork()
	if _, err := cmRun(t, w, cmPoly(rationalOne, rationalOne), 1, NoOpTracer{}); err != nil {
		t.Fatal(err)
	}
	cases := []struct {
		name     string
		num      *PolyOverField
		denConst int64
	}{
		{"factor x, which D does not kill", cmPoly(x, x), 1},
		{"not a multiple", cmPoly(a, rationalOne), 1},
		{"a multiple over another denominator", cmPoly(a, a), 2},
		{"another degree in y", NewPolyOverFieldConst(a), 1},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			before := atomic.LoadInt32(&calls)
			if _, err := cmRun(t, w, tc.num, tc.denConst, NoOpTracer{}); err != nil {
				t.Fatal(err)
			}
			if atomic.LoadInt32(&calls) != before+1 {
				t.Fatalf("the integrator did not run (calls %d -> %d)", before, atomic.LoadInt32(&calls))
			}
		})
	}
}

// Only a decline is reused across a factor. A proof would carry a reason written for the other
// integrand, an answer would need rescaling, and an error may come from a budget the factor changes.
func TestCallAlgebraicIntegrator_ReusesOnlyDeclinesAcrossAFactor(t *testing.T) {
	cases := []struct {
		name  string
		build func(fNum, fDen *PolyOverField) (*IntegrationResult, error)
	}{
		{"elementary answer", func(fNum, fDen *PolyOverField) (*IntegrationResult, error) {
			return &IntegrationResult{RationalPartNum: fNum, RationalPartDen: fDen, IsElementary: true}, nil
		}},
		{"certified verdict", func(fNum, fDen *PolyOverField) (*IntegrationResult, error) {
			r, err := bareDecline(fNum, fDen)
			r.NonElementaryReason = "certified non-elementary (test)"
			r.NonElementarySemantics = IntegrationSemanticProvedNonElementary
			return r, err
		}},
		{"semantics without a reason", func(fNum, fDen *PolyOverField) (*IntegrationResult, error) {
			r, err := bareDecline(fNum, fDen)
			r.NonElementarySemantics = IntegrationSemanticUnsupported
			return r, err
		}},
		{"residue-criterion proof", func(fNum, fDen *PolyOverField) (*IntegrationResult, error) {
			r, err := bareDecline(fNum, fDen)
			r.residueCriterionProof = "test proof"
			return r, err
		}},
		{"partial log part", func(fNum, fDen *PolyOverField) (*IntegrationResult, error) {
			r, err := bareDecline(fNum, fDen)
			r.LogParts = []LogPart{{CoeffPoly: NewPolyOverFieldConst(rationalOne), ArgPoly: NewPolyOverFieldVar("x")}}
			return r, err
		}},
		{"error", func(fNum, fDen *PolyOverField) (*IntegrationResult, error) {
			return nil, errors.New("stub budget refusal")
		}},
		{"certificate", func(fNum, fDen *PolyOverField) (*IntegrationResult, error) {
			r, err := bareDecline(fNum, fDen)
			r.NonElementaryCertificate = &NoSolutionCertificate{}
			return r, err
		}},
		{"mixed log case", func(fNum, fDen *PolyOverField) (*IntegrationResult, error) {
			r, err := bareDecline(fNum, fDen)
			r.NonElementaryByMixedLogCase = true
			return r, err
		}},
		{"arctan part", func(fNum, fDen *PolyOverField) (*IntegrationResult, error) {
			r, err := bareDecline(fNum, fDen)
			r.ArctanParts = []*RealLogTerm{{Coeff: rationalOne, Arg: cmVar("x"), IsArctan: true}}
			return r, err
		}},
		{"display substitutions", func(fNum, fDen *PolyOverField) (*IntegrationResult, error) {
			r, err := bareDecline(fNum, fDen)
			r.VarSubstitutions = map[string]string{"E": "exp(x)"}
			return r, err
		}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var calls int32
			stubAlgebraicIntegratorWith(t, &calls, nil, tc.build)
			w := newIntegrationRouteWork()
			a := cmVar("a")
			cmRun(t, w, cmPoly(rationalOne, rationalOne), 1, NoOpTracer{})
			cmRun(t, w, cmPoly(a, a), 1, NoOpTracer{})
			if calls != 2 {
				t.Fatalf("the integrator ran %d times, want 2: a %s must not be reused for a multiple", calls, tc.name)
			}
			// The exact repeat is still served by the memo.
			cmRun(t, w, cmPoly(a, a), 1, NoOpTracer{})
			if calls != 2 {
				t.Fatalf("the exact repeat ran again (calls=%d)", calls)
			}
		})
	}
}

// A loud tracer is told that the decline was reused for a multiple and that nothing ran; the steps
// of the earlier run are NOT replayed, because they were taken on another integrand.
func TestCallAlgebraicIntegrator_TraceOnReuseForAConstantMultiple(t *testing.T) {
	var calls int32
	stubAlgebraicIntegratorWith(t, &calls, func(tr Tracer) {
		tr.PushSection("Stub Trager")
		tr.AddStep("Stub step", "stub", "")
		tr.PopSection()
	}, bareDecline)
	w := newIntegrationRouteWork()
	a := cmVar("a")
	if _, err := cmRun(t, w, cmPoly(rationalOne, rationalOne), 1, NewStructuredTracer("x")); err != nil {
		t.Fatal(err)
	}
	second := NewStructuredTracer("x")
	if _, err := cmRun(t, w, cmPoly(a, a), 1, second); err != nil {
		t.Fatal(err)
	}
	if calls != 1 {
		t.Fatalf("calls=%d, want 1", calls)
	}
	var titles []string
	var note string
	for _, e := range second.Entries() {
		titles = append(titles, string(e.Type)+":"+e.Title)
		if e.Title == "Algebraic core decline reused for a constant multiple" {
			note = e.Description + " " + e.Formula
		}
	}
	want := "section_start:Algebraic core (reused) step:Algebraic core decline reused for a constant multiple section_end:Algebraic core (reused)"
	if got := strings.Join(titles, " "); got != want {
		t.Fatalf("trace:\n got %s\nwant %s", got, want)
	}
	for _, s := range []string{"NOT run again", "not a verdict", "factor = a"} {
		if !strings.Contains(note, s) {
			t.Errorf("the reuse step should mention %q: %q", s, note)
		}
	}
}

// The algebraic package's undecided Trager outcome carries Hermite reduction's rational part and NO
// explicit remainder (algebraicResultToPolynomial leaves NonElementaryPart nil; the remainder is
// f - D(R)). Scaling R scales the implicit remainder with it, and the remainder stays implicit.
func TestCallAlgebraicIntegrator_ScalesAnImplicitRemainderDecline(t *testing.T) {
	var calls int32
	stubAlgebraicIntegratorWith(t, &calls, nil, func(fNum, fDen *PolyOverField) (*IntegrationResult, error) {
		return &IntegrationResult{
			RationalPartNum: fNum,
			RationalPartDen: NewPolyOverFieldConst(rationalOne),
			IsElementary:    false,
		}, nil
	})
	w := newIntegrationRouteWork()
	a := cmVar("a")
	first, _ := cmRun(t, w, cmPoly(rationalOne, rationalOne), 1, NoOpTracer{})
	got, err := cmRun(t, w, cmPoly(a, a), 1, NoOpTracer{})
	if err != nil || calls != 1 {
		t.Fatalf("calls=%d err=%v, want one run", calls, err)
	}
	if got.NonElementaryPart != nil {
		t.Fatalf("an implicit remainder became explicit: %v", got.NonElementaryPart)
	}
	if want := NewPolyOverFieldConst(a).Mul(first.RationalPartNum); !got.RationalPartNum.Sub(want).IsZero() {
		t.Fatalf("rational part %v, want %v", got.RationalPartNum, want)
	}
}

// Each reuse is a private copy, a reuse stores nothing, and a degree-0 numerator pair reuses too.
func TestCallAlgebraicIntegrator_ReuseForAMultipleIsAPrivateCopyAndStoresNothing(t *testing.T) {
	var calls int32
	stubAlgebraicIntegratorWith(t, &calls, nil, bareDecline)
	w := newIntegrationRouteWork()
	a := cmVar("a")
	cmRun(t, w, NewPolyOverFieldConst(rationalOne), 1, NoOpTracer{})
	r1, _ := cmRun(t, w, NewPolyOverFieldConst(a), 1, NoOpTracer{})
	want := r1.NonElementaryPart.Mul(rationalOne)
	r1.NonElementaryPart = cmVar("z") // scribble on the first reuse
	r2, _ := cmRun(t, w, NewPolyOverFieldConst(a), 1, NoOpTracer{})
	if calls != 1 {
		t.Fatalf("calls=%d, want 1", calls)
	}
	if r2.NonElementaryPart == nil || !r2.NonElementaryPart.Sub(want).IsZero() {
		t.Fatalf("mutating one reuse changed the next: %v, want %v", r2.NonElementaryPart, want)
	}
	if n := w.algebraicCoreEntries(); n != 1 {
		t.Fatalf("the memo holds %d entries, want 1: a reuse must store nothing", n)
	}
}

// isScalableAlgebraicDecline must look at every field of IntegrationResult. A field added later is
// treated as not scalable until it is classified here, like TestCloneIntegrationResultDeep_EveryFieldIsHandled.
func TestIsScalableAlgebraicDecline_EveryFieldIsClassified(t *testing.T) {
	linear := map[string]bool{"RationalPartNum": true, "RationalPartDen": true, "NonElementaryPart": true}
	base := func() *IntegrationResult {
		r, _ := bareDecline(cmPoly(rationalOne, rationalOne), NewPolyOverFieldVar("x"))
		return r
	}
	if !isScalableAlgebraicDecline(base(), nil) {
		t.Fatal("a bare decline is not scalable")
	}
	typ := reflect.TypeOf(IntegrationResult{})
	for i := 0; i < typ.NumField(); i++ {
		f := typ.Field(i)
		if linear[f.Name] {
			continue
		}
		r := base()
		switch f.Name {
		case "residueCriterionProof":
			r.residueCriterionProof = "proof"
		default:
			if !f.IsExported() {
				t.Fatalf("unexported field %s: classify it in isScalableAlgebraicDecline and here", f.Name)
			}
			v := reflect.ValueOf(r).Elem().Field(i)
			if !setNonZero(v) {
				t.Fatalf("field %s of kind %s: teach setNonZero to fill it", f.Name, v.Kind())
			}
		}
		if isScalableAlgebraicDecline(r, nil) {
			t.Errorf("a decline with %s set is treated as scalable: classify the field", f.Name)
		}
	}
}

// setNonZero gives v a non-zero value of its type.
func setNonZero(v reflect.Value) bool {
	switch v.Kind() {
	case reflect.Bool:
		v.SetBool(true)
	case reflect.String:
		v.SetString("x")
	case reflect.Ptr:
		v.Set(reflect.New(v.Type().Elem()))
	case reflect.Slice:
		v.Set(reflect.MakeSlice(v.Type(), 1, 1))
	case reflect.Map:
		m := reflect.MakeMapWithSize(v.Type(), 1)
		m.SetMapIndex(reflect.Zero(v.Type().Key()), reflect.Zero(v.Type().Elem()))
		v.Set(m)
	default:
		return false
	}
	return true
}

func TestConstantMultipleFactor(t *testing.T) {
	x, a, tt := cmVar("x"), cmVar("a"), cmVar("t")
	dx := CreateBaseDiffOperator("x")
	// D(t) = t: t is an exponential monomial over Q(x).
	tower := dx.Clone()
	tower.VarDeriv["t"] = tt
	base := cmPoly(x, rationalOne) // x*y + 1
	cases := []struct {
		name string
		num  *PolyOverField
		D    *DiffOperator
		want *RationalFunc
	}{
		{"parameter", cmPoly(x.Mul(a), a), dx, a},
		{"number", cmPoly(x.Mul(memoRat(2, 7)), memoRat(2, 7)), dx, memoRat(2, 7)},
		{"identical", cmPoly(x, rationalOne), dx, rationalOne},
		{"factor x", cmPoly(x.Mul(x), x), dx, nil},
		{"factor t, a monomial", cmPoly(x.Mul(tt), tt), tower, nil},
		{"factor t, a constant of d/dx alone", cmPoly(x.Mul(tt), tt), dx, tt},
		{"not proportional", cmPoly(x.Mul(a), rationalOne), dx, nil},
		{"zero", NewPolyOverFieldZero(), dx, nil},
		{"no derivation", cmPoly(x.Mul(a), a), nil, nil},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, ok := constantMultipleFactor(tc.num, base, tc.D)
			if tc.want == nil {
				if ok {
					t.Fatalf("accepted factor %v", got)
				}
				return
			}
			if !ok || got == nil || !got.Sub(tc.want).IsZero() {
				t.Fatalf("factor %v ok=%v, want %v", got, ok, tc.want)
			}
		})
	}
}
