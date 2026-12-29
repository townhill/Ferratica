package polynomial

// Dual-number (value and derivative) kernels at 256 bits for functions the float64 complex-AD evaluator cdEval
// knows and the extended 256-bit evaluator (rsBigEnv) declined, so that the final refuter, which refutes an
// answer only when the 256-bit evaluation confirms the float64 mismatch (preExactBigCompare), could never refute
// an answer containing them (Ferratica-2j83o). Found with lowhx: the wrong Clausen answers shipped
// as certified because the confirmer had no Cl_2, and a probe then showed the same for arccot(x) against
// 1/(1+x^2), 2*arcsec(x), FresnelS(x) against sin(x^2), Li_2(x) and lambertw(x), each wrong everywhere.
//
// Each value comes from an exact kernel, never lifted from complex128, and each derivative is exact 256-bit
// algebra, in the conventions of the float64 evaluator they confirm:
//
//	Li_2(z)            bigPolylog(2, z), principal branch, cut [1, inf) (NIST 25.12.1, 25.12.2 and the
//	                   text after it); D Li_2(z) = -log(1 - z)/z (from 25.12.2), = 1 at z = 0
//	arccot, arcsec,    arctan(1/z), arccos(1/z), arcsin(1/z) as cdEval reads them, through the reciprocal
//	arccsc             (NIST 4.23.7-4.23.9); the chain rule through w = 1/z, D w = -1/z^2
//	S(z), C(z)         bigFresnel (DLMF 7.2.7-7.2.8, the pi/2 normalisation); D S = sin(pi z^2/2),
//	                   D C = cos(pi z^2/2) (DLMF 7.2.7-7.2.8 differentiated)
//	W(z)               bigLambertW, principal branch (NIST 4.13); D W = W/(z (1 + W)), from differentiating
//	                   W exp(W) = z; = 1 at z = 0
//
// Only the extended environment admits them (the refuter and the certificate's high-precision pass); a decline
// is "256-bit evaluation unavailable", never a mismatch.

import "math/big"

// rsBigFromBigC converts a kernel value to the evaluator's complex type at the working precision.
func rsBigFromBigC(v bigC) rsBigComplex {
	return rsBigComplex{rsBFloat().Set(v.re), rsBFloat().Set(v.im)}
}

// bigCFromRSBig converts the evaluator's complex type to a kernel argument.
func bigCFromRSBig(v rsBigComplex) bigC {
	return bigC{new(big.Float).SetPrec(rsBigPrec).Set(v.re), new(big.Float).SetPrec(rsBigPrec).Set(v.im)}
}

// evalVetoKernelCall evaluates one of the functions above; handled=false when name is none of them.
func (env *rsBigEnv) evalVetoKernelCall(name string, a rsBigDual) (out rsBigDual, handled, ok bool) {
	switch name {
	case "li2", "li_2", "dilog", "dilogarithm":
		out, ok = env.evalDilogDual(a)
	case "acot", "arccot", "asec", "arcsec", "acsc", "arccsc":
		out, ok = env.evalReciprocalInverseDual(name, a)
	case "fresnels", "fresnelc":
		out, ok = env.evalFresnelDual(name == "fresnels", a)
	case "lambertw", "lambert_w", "productlog":
		out, ok = env.evalLambertWDual(a)
	default:
		return rsBigDual{}, false, false
	}
	return out, true, ok
}

// evalDilogDual is Li_2(z) with the derivative -log(1 - z)/z.
func (env *rsBigEnv) evalDilogDual(a rsBigDual) (rsBigDual, bool) {
	value, ok := env.bigPolylog(2, a.v)
	if !ok {
		return rsBigDual{}, false
	}
	if a.d.isZero() {
		return rsBigDual{value, rsBigZero()}, true
	}
	if a.v.isZero() {
		return rsBigDual{value, a.d}, true
	}
	lg, ok := env.bigLog(rsBigSub(rsBigOne(), a.v))
	if !ok {
		return rsBigDual{}, false
	}
	slope, ok := rsBigDiv(rsBigNeg(lg), a.v)
	if !ok {
		return rsBigDual{}, false
	}
	return rsBigDual{value, rsBigMul(slope, a.d)}, true
}

// evalReciprocalInverseDual is arccot, arcsec or arccsc read through w = 1/z, as the asech and acsch case of
// evalCall reads arcsech and arccsch.
func (env *rsBigEnv) evalReciprocalInverseDual(name string, a rsBigDual) (rsBigDual, bool) {
	w, ok := rsBigDiv(rsBigOne(), a.v)
	if !ok {
		return rsBigDual{}, false
	}
	dw, ok := rsBigDiv(a.d, rsBigMul(a.v, a.v))
	if !ok {
		return rsBigDual{}, false
	}
	reciprocal := rsBigDual{w, rsBigNeg(dw)}
	switch name {
	case "acot", "arccot":
		return env.evalCall("atan", reciprocal)
	case "asec", "arcsec":
		return env.evalCall("acos", reciprocal)
	default:
		return env.evalCall("asin", reciprocal)
	}
}

// evalFresnelDual is S(z) (sine) or C(z) with the derivative sin(pi z^2/2) or cos(pi z^2/2).
func (env *rsBigEnv) evalFresnelDual(sine bool, a rsBigDual) (rsBigDual, bool) {
	c, s, ok := bigFresnel(bigCFromRSBig(a.v), rsBigPrec)
	if !ok {
		return rsBigDual{}, false
	}
	value := rsBigFromBigC(c)
	if sine {
		value = rsBigFromBigC(s)
	}
	if a.d.isZero() {
		return rsBigDual{value, rsBigZero()}, true
	}
	halfPi := rsBFloat().Quo(rsTransConsts().pi, rsBFloat().SetInt64(2))
	sv, cv, ok := env.bigSinCos(rsBigScale(rsBigMul(a.v, a.v), halfPi))
	if !ok {
		return rsBigDual{}, false
	}
	slope := cv
	if sine {
		slope = sv
	}
	return rsBigDual{value, rsBigMul(slope, a.d)}, true
}

// evalLambertWDual is the principal W(z) with the derivative W/(z (1 + W)).
func (env *rsBigEnv) evalLambertWDual(a rsBigDual) (rsBigDual, bool) {
	wv, ok := bigLambertW(bigCFromRSBig(a.v), rsBigPrec)
	if !ok {
		return rsBigDual{}, false
	}
	w := rsBigFromBigC(wv)
	if a.d.isZero() {
		return rsBigDual{w, rsBigZero()}, true
	}
	if a.v.isZero() {
		return rsBigDual{w, a.d}, true
	}
	slope, ok := rsBigDiv(w, rsBigMul(a.v, rsBigAdd(rsBigOne(), w)))
	if !ok {
		return rsBigDual{}, false
	}
	return rsBigDual{w, rsBigMul(slope, a.d)}, true
}
