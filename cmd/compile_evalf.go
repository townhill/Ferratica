package cmd

import (
	"math"

	"ferratica/polynomial"
)

// compileElsewhere is the f64eval.Elsewhere of the compile command: a call that has no float64 kernel is
// evaluated by the evaluator behind evalf, with a symbol for each argument. The value is the one evalf
// gives at the float64 values of the arguments, rounded to float64, and NaN where evalf has none or it is
// not real.
func compileElsewhere(text string, names []string) (func([]float64) float64, error) {
	ev, err := polynomial.NewAnswerEvaluator(text, names[len(names)-1])
	if err != nil {
		return nil, err
	}
	point := make(map[string]complex128, len(names))
	return func(values []float64) float64 {
		for i, name := range names {
			point[name] = complex(values[i], 0)
		}
		return realAnswerValue(ev.Eval(point))
	}, nil
}

// realAnswerValue is the float64 value of a real v, and NaN otherwise. An imaginary part within the
// rounding of the evaluator's float64 functions, 1e-14 of the real part, is none.
func realAnswerValue(v polynomial.AnswerValue) float64 {
	if v.Err != "" || v.Re == nil {
		return math.NaN()
	}
	re, _ := v.Re.Float64()
	if v.Im != nil {
		if im, _ := v.Im.Float64(); math.Abs(im) > 1e-14*math.Abs(re) {
			return math.NaN()
		}
	}
	return re
}
