package polynomial

import (
	"math/cmplx"
	"strings"
	"testing"
)

// benchStylePoints are the real sample points of the casbench integration check (lib/common.jl).
var benchStylePoints = []float64{0.21, 0.31, 0.43, 0.57, 0.71, 0.83}

// benchStyleVerified integrates integrand and checks the answer the way the casbench integration check does: the
// central difference (h = 1e-5) of the answer's values must match the integrand to 2e-4 relative at every real
// point of every parameter set, a point counting only where the integrand is real and finite, and at four or more
// points of the first set. It returns the answer.
func benchStyleVerified(t *testing.T, integrand string, paramSets ...map[string]float64) string {
	t.Helper()
	answer, err := IntegrateString(integrand, "x")
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	if strings.TrimSpace(answer) == "" {
		t.Fatalf("%s: empty answer", integrand)
	}
	F, err := NewAnswerEvaluator(answer, "x")
	if err != nil {
		t.Fatalf("%s: answer %q: %v", integrand, answer, err)
	}
	f, err := NewAnswerEvaluator(integrand, "x")
	if err != nil {
		t.Fatalf("%s: %v", integrand, err)
	}
	const h = 1e-5
	value := func(ev *AnswerEvaluator, x float64, params map[string]float64) (complex128, bool) {
		point := map[string]complex128{"x": complex(x, 0)}
		for k, v := range params {
			point[k] = complex(v, 0)
		}
		v := ev.Eval(point)
		if v.Err != "" {
			return 0, false
		}
		re, _ := v.Re.Float64()
		im, _ := v.Im.Float64()
		return complex(re, im), true
	}
	for i, params := range paramSets {
		ok := 0
		for _, x0 := range benchStylePoints {
			want, okW := value(f, x0, params)
			if !okW || cmplx.IsNaN(want) || cmplx.IsInf(want) || imag(want) != 0 {
				continue
			}
			hi, okH := value(F, x0+h, params)
			lo, okL := value(F, x0-h, params)
			if !okH || !okL {
				t.Errorf("%s, set %d: the answer has no value near x = %g\nanswer: %s", integrand, i+1, x0, answer)
				continue
			}
			got := (hi - lo) / (2 * h)
			if cmplx.Abs(got-want) > 2e-4*cmplx.Abs(want) && cmplx.Abs(got-want) > 2e-4 {
				t.Errorf("%s, set %d, x = %g: central difference %v, integrand %v\nanswer: %s", integrand, i+1, x0, got, want, answer)
				continue
			}
			ok++
		}
		// The first set must verify at four points; a later set counts only where the integrand is real there, and
		// any mismatch or missing value fails it (above), as in the bench, where a second set with no real sample
		// neither verifies nor refutes.
		if i == 0 && ok < 4 {
			t.Errorf("%s, set %d: %d points verified, want at least 4\nanswer: %s", integrand, i+1, ok, answer)
		}
	}
	return answer
}

// benchStyleParams are the fixed parameter values of casbench (lib/integration_check.jl, FPARAMS) restricted to
// names, with e and i spelled par_e and par_i as the CLI adapter sends them.
func benchStyleParams(names string, values map[string]float64) map[string]float64 {
	all := map[string]float64{"a": 1.7, "b": 0.6, "c": 2.3, "d": 1.1, "e": 0.7, "f": 1.3, "g": 0.9, "h": 1.9, "m": 2.5,
		"n": 1.5, "p": 0.8, "q": 1.2, "r": 2.1, "s": 1.9, "k": 2.0, "j": 0.35, "i": 0.65, "A": 1.4, "B": 0.9, "C": 2.2,
		"D": 0.5, "F": 1.6, "t": 0.75}
	for k, v := range values {
		all[k] = v
	}
	out := map[string]float64{}
	for _, name := range strings.Fields(names) {
		key := name
		if name == "e" || name == "i" {
			key = "par_" + name
		}
		out[key] = all[name]
	}
	return out
}
