package polynomial

import (
	"sort"

	"ferratica/ast"
)

// The logarithm the builder adjoins for an inverse hyperbolic tangent prints as the inverse function
// it came from (Ferratica-ry8rt; first done as Ferratica-abpv2 in 268c0b5e6, which the
// baseline restore e240a1ef4 took out again).
//
// buildAtanh reads atanh(u) as (1/2)*log((1+u)/(1-u)) and buildAcoth reads acoth(u) as atanh(1/u)
// (NIST Handbook 4.37.9). In the differential field that is exact: t = log((1+u)/(1-u)) and 2*atanh(u)
// have the same derivative 2u'/(1-u^2). As functions they differ by a locally constant multiple of
// i*pi wherever (1+u)/(1-u) is negative, that is on the cut of atanh (Corless-Jeffrey, The Unwinding
// Number, eq. (5) p.29: ln(e^z) = z + 2*pi*i*K(z)). The principal log gives atanh(2) the CLOCKWISE value
// 0.549 + i*pi/2, whereas inverse functions take their cuts counter-clockwise (Ferratica-k0co7,
// bmhw9), atanh(2) = 0.549 - i*pi/2 = (1/2)*(log(1+2) - log(1-2)).
//
// A constant times t still differentiates correctly, but an antiderivative found by parts carries t
// with an x-dependent coefficient, (x/2)*t for atanh(x), and the locally constant i*pi then becomes
// i*pi/2 in the derivative: the conjugate of the integrand for x > 1. Printing t as 2*arctanh(u), the
// very function of the integrand, makes the answer's derivative the integrand on every real interval.
//
// The tower is unchanged. What changes is what a generator with a Display MEANS, and so what an explicit
// log(...) of the integrand that the tower expresses through such a generator must return: with
// L = log(a) the principal logarithm and v the generator now read as 2*arctanh(u), L = v + d with
// d = (log(a) - 2*arctanh(u)) a locally constant function (0 or +-2*pi*i). d is adjoined as a constant
// symbol with that display, like the constant of a dependent logarithm (dependentLogWithConstant,
// Bronstein p.285, Ferratica-0y53q.1), and never assumed zero.

// atanhLogRequest names the log((1+u)/(1-u)) call node buildAtanhLog builds, and how its generator
// prints.
type atanhLogRequest struct {
	call    *ast.CallExpr
	display string
	// honoured is set once the value built for call is the inverse function and not the logarithm.
	honoured bool
}

// buildLog builds log(f). When c is the logarithm buildAtanhLog asked for, the result is the inverse
// function 2*arctanh(u): a path of buildLogFor that returned the principal logarithm instead (a
// constant argument, log(k*x) = log(x) + log(k), ...) is corrected by the locally constant defect.
func (fb *FieldBuilder) buildLog(c *ast.CallExpr) (*RationalFunc, error) {
	req := fb.takeAtanhLogRequest(c)
	value, err := fb.buildLogFor(c, req)
	if err != nil || value == nil || req == nil || req.honoured || len(c.Args) != 1 {
		return value, err
	}
	return value.Sub(fb.atanhLogDefect("log("+ast.Format(c.Args[0])+")", req.display)), nil
}

// atanhMonomialDisplay is (2*fn(arg)): the generator t = 2*fn(arg), parenthesized because it is
// substituted for a token inside products, quotients and powers.
func atanhMonomialDisplay(fn string, arg ast.Expr) string {
	return "(2*" + fn + "(" + ast.Format(arg) + "))"
}

// takeAtanhLogRequest returns the pending request when c is the call it names, and clears it, so the
// logarithms built inside u never see it.
func (fb *FieldBuilder) takeAtanhLogRequest(c *ast.CallExpr) *atanhLogRequest {
	req := fb.pendingAtanhLog
	if req == nil || req.call != c {
		return nil
	}
	fb.pendingAtanhLog = nil
	return req
}

// forwardAtanhLogRequest passes req on to next, the call buildLog rebuilds c as.
func (fb *FieldBuilder) forwardAtanhLogRequest(req *atanhLogRequest, next *ast.CallExpr) {
	if req != nil {
		req.honoured = true
		fb.pendingAtanhLog = &atanhLogRequest{call: next, display: req.display}
	}
}

// atanhLogDisplay is the display of a generator adjoined for req ("" for an explicit log), which is
// thereby honoured.
func atanhLogDisplay(req *atanhLogRequest) string {
	if req == nil {
		return ""
	}
	req.honoured = true
	return req.display
}

// atanhLogDefect is the constant symbol d = (logDisplay - fnDisplay), the locally constant difference
// between a principal logarithm and the inverse function printed for it. One symbol per display. Its
// class is "may vanish": d is 0 off the cut of the inverse function.
func (fb *FieldBuilder) atanhLogDefect(logDisplay, fnDisplay string) *RationalFunc {
	display := "(" + logDisplay + " - " + fnDisplay + ")"
	cVar := fb.ensureSymbolicConstant("atanhlogdefect:"+display, "clogd", ExtensionInfo{FuncName: "const", ArgStr: display})
	if fb.dependentLogConstants == nil {
		fb.dependentLogConstants = make(map[string]dependentLogConstantClass)
	}
	if _, seen := fb.dependentLogConstants[cVar]; !seen {
		fb.dependentLogConstants[cVar] = dependentLogConstantMayVanish
		if fb.Field != nil {
			fb.Field.FreeParameters.noteDependentLogConstant(cVar, dependentLogConstantMayVanish)
		}
	}
	return NewRationalFunc(NewPolyVar(cVar), polyOne)
}

// hasDependentLogConstant reports whether r contains a constant c = log(a) - v of a dependent logarithm.
// Such a c is defined by its display, in which v is already printed with the generators' displays, so
// v + c is log(a) whatever the generators in v print as.
func (fb *FieldBuilder) hasDependentLogConstant(r *RationalFunc) bool {
	for c := range fb.dependentLogConstants {
		if rationalFuncDependsOnVar(r, c) {
			return true
		}
	}
	return false
}

// logReadingOfDisplayedGenerators rewrites r, an expression in which every log generator v stands for
// its principal logarithm, for the tower's displays: a generator printed as an inverse function is
// replaced by v + d, d its atanhLogDefect.
func (fb *FieldBuilder) logReadingOfDisplayedGenerators(r *RationalFunc) *RationalFunc {
	var displayed []string
	for v, info := range fb.VarToExpr {
		if info.Display != "" && info.FuncName == "log" && rationalFuncDependsOnVar(r, v) {
			displayed = append(displayed, v)
		}
	}
	sort.Strings(displayed)
	for _, v := range displayed {
		info := fb.VarToExpr[v]
		d := fb.atanhLogDefect("log("+info.ArgStr+")", info.Display)
		r = substituteVarInRationalFunc(r, v, NewRationalFunc(NewPolyVar(v), polyOne).Add(d))
	}
	return r
}

// atanhAwareLogValue turns value, what buildLog found for log(argRat) with every log generator read as
// its principal logarithm, into the element the caller asked for: log(argRat) itself for an explicit
// logarithm (req nil), and the inverse function req.display for the logarithm of an atanh or acoth.
func (fb *FieldBuilder) atanhAwareLogValue(value, argRat *RationalFunc, req *atanhLogRequest) *RationalFunc {
	if value == nil {
		return nil
	}
	exact := fb.hasDependentLogConstant(value)
	if req == nil {
		if exact {
			return value
		}
		return fb.logReadingOfDisplayedGenerators(value)
	}
	req.honoured = true
	if v, ok := singleVariableName(value); ok && fb.VarToExpr[v].Display == req.display {
		return value
	}
	if !exact {
		value = fb.logReadingOfDisplayedGenerators(value)
	}
	logDisplay := "log(" + fb.FormatWithSubstitution(argRat.String()) + ")"
	return value.Sub(fb.atanhLogDefect(logDisplay, req.display))
}

// singleVariableName returns v when r is exactly the variable v.
func singleVariableName(r *RationalFunc) (string, bool) {
	if r == nil || r.Num == nil || r.Den == nil {
		return "", false
	}
	vars := append(collectPolyVariables(r.Num), collectPolyVariables(r.Den)...)
	if len(vars) != 1 {
		return "", false
	}
	if !r.Sub(NewRationalFunc(NewPolyVar(vars[0]), polyOne)).Simplify().IsZero() {
		return "", false
	}
	return vars[0], true
}
