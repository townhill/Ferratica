package polynomial

import (
	"fmt"
	"math/big"

	"ferratica/ast"
)

type gaussianInteger struct {
	Re *big.Int
	Im *big.Int
}

type GaussianDivStringResult struct {
	Quotient  string
	Remainder string
}

var (
	gaussianZero   = &gaussianInteger{Re: big.NewInt(0), Im: big.NewInt(0)}
	gaussianOne    = &gaussianInteger{Re: big.NewInt(1), Im: big.NewInt(0)}
	gaussianMinus1 = &gaussianInteger{Re: big.NewInt(-1), Im: big.NewInt(0)}
	gaussianI      = &gaussianInteger{Re: big.NewInt(0), Im: big.NewInt(1)}
	gaussianMinusI = &gaussianInteger{Re: big.NewInt(0), Im: big.NewInt(-1)}
)

func cloneGaussianInteger(z *gaussianInteger) *gaussianInteger {
	if z == nil {
		return &gaussianInteger{Re: big.NewInt(0), Im: big.NewInt(0)}
	}
	return &gaussianInteger{
		Re: new(big.Int).Set(z.Re),
		Im: new(big.Int).Set(z.Im),
	}
}

func (z *gaussianInteger) isZero() bool {
	return z == nil || (z.Re.Sign() == 0 && z.Im.Sign() == 0)
}

func (z *gaussianInteger) norm() *big.Int {
	if z == nil {
		return big.NewInt(0)
	}
	re2 := new(big.Int).Mul(new(big.Int).Set(z.Re), z.Re)
	im2 := new(big.Int).Mul(new(big.Int).Set(z.Im), z.Im)
	return re2.Add(re2, im2)
}

func (z *gaussianInteger) sub(other *gaussianInteger) *gaussianInteger {
	return &gaussianInteger{
		Re: new(big.Int).Sub(new(big.Int).Set(z.Re), other.Re),
		Im: new(big.Int).Sub(new(big.Int).Set(z.Im), other.Im),
	}
}

func (z *gaussianInteger) mul(other *gaussianInteger) *gaussianInteger {
	ac := new(big.Int).Mul(new(big.Int).Set(z.Re), other.Re)
	bd := new(big.Int).Mul(new(big.Int).Set(z.Im), other.Im)
	ad := new(big.Int).Mul(new(big.Int).Set(z.Re), other.Im)
	bc := new(big.Int).Mul(new(big.Int).Set(z.Im), other.Re)
	return &gaussianInteger{
		Re: new(big.Int).Sub(ac, bd),
		Im: new(big.Int).Add(ad, bc),
	}
}

func gaussianUnitCandidates() []struct {
	name string
	val  *gaussianInteger
} {
	return []struct {
		name string
		val  *gaussianInteger
	}{
		{name: "1", val: gaussianOne},
		{name: "-1", val: gaussianMinus1},
		{name: "i", val: gaussianI},
		{name: "-i", val: gaussianMinusI},
	}
}

func canonicalGaussianAssociate(z *gaussianInteger) (*gaussianInteger, *gaussianInteger) {
	if z == nil || z.isZero() {
		return cloneGaussianInteger(gaussianZero), cloneGaussianInteger(gaussianOne)
	}
	var best *gaussianInteger
	var bestUnit *gaussianInteger
	bestText := ""
	for _, cand := range gaussianUnitCandidates() {
		value := cand.val.mul(z)
		if isCanonicalGaussianRepresentative(value) {
			return value, cloneGaussianInteger(cand.val)
		}
		text := formatGaussianInteger(value)
		if best == nil || text < bestText {
			best = value
			bestUnit = cloneGaussianInteger(cand.val)
			bestText = text
		}
	}
	return best, bestUnit
}

func isCanonicalGaussianRepresentative(z *gaussianInteger) bool {
	if z == nil || z.isZero() {
		return true
	}
	reSign := z.Re.Sign()
	imSign := z.Im.Sign()
	return (reSign > 0 && imSign >= 0) || (reSign == 0 && imSign > 0)
}

func roundRatNearest(r *big.Rat) *big.Int {
	if r == nil {
		return big.NewInt(0)
	}
	num := new(big.Int).Set(r.Num())
	den := new(big.Int).Set(r.Denom())
	if den.Sign() == 0 {
		return big.NewInt(0)
	}
	absNum := new(big.Int).Abs(num)
	q := new(big.Int)
	rem := new(big.Int)
	q.QuoRem(absNum, den, rem)
	twiceRem := new(big.Int).Lsh(new(big.Int).Set(rem), 1)
	if twiceRem.Cmp(den) >= 0 {
		q.Add(q, big.NewInt(1))
	}
	if num.Sign() < 0 {
		q.Neg(q)
	}
	return q
}

func compareGaussianIntegers(a, b *gaussianInteger) int {
	if a == nil && b == nil {
		return 0
	}
	if a == nil {
		return -1
	}
	if b == nil {
		return 1
	}
	if cmp := a.Re.Cmp(b.Re); cmp != 0 {
		return cmp
	}
	return a.Im.Cmp(b.Im)
}

func gaussianDivMod(a, b *gaussianInteger) (*gaussianInteger, *gaussianInteger, error) {
	if b == nil || b.isZero() {
		return nil, nil, fmt.Errorf("gaussian divisor must be non-zero")
	}
	den := b.norm()
	reNum := new(big.Int).Add(
		new(big.Int).Mul(new(big.Int).Set(a.Re), b.Re),
		new(big.Int).Mul(new(big.Int).Set(a.Im), b.Im),
	)
	imNum := new(big.Int).Sub(
		new(big.Int).Mul(new(big.Int).Set(a.Im), b.Re),
		new(big.Int).Mul(new(big.Int).Set(a.Re), b.Im),
	)
	baseRe := roundRatNearest(new(big.Rat).SetFrac(reNum, den))
	baseIm := roundRatNearest(new(big.Rat).SetFrac(imNum, den))

	var bestQ *gaussianInteger
	var bestR *gaussianInteger
	var bestNorm *big.Int
	for _, dRe := range []int64{-1, 0, 1} {
		for _, dIm := range []int64{-1, 0, 1} {
			q := &gaussianInteger{
				Re: new(big.Int).Add(new(big.Int).Set(baseRe), big.NewInt(dRe)),
				Im: new(big.Int).Add(new(big.Int).Set(baseIm), big.NewInt(dIm)),
			}
			r := a.sub(b.mul(q))
			n := r.norm()
			if bestNorm == nil || n.Cmp(bestNorm) < 0 || (n.Cmp(bestNorm) == 0 && compareGaussianIntegers(q, bestQ) < 0) {
				bestQ = q
				bestR = r
				bestNorm = n
			}
		}
	}
	if bestNorm == nil || bestNorm.Cmp(den) >= 0 {
		return nil, nil, fmt.Errorf("failed to compute Gaussian division remainder smaller than divisor norm")
	}
	return bestQ, bestR, nil
}

func gaussianGCD(a, b *gaussianInteger) (*gaussianInteger, error) {
	if (a == nil || a.isZero()) && (b == nil || b.isZero()) {
		return nil, fmt.Errorf("gaussian_gcd(0, 0) is undefined")
	}
	if a == nil || a.isZero() {
		g, _ := canonicalGaussianAssociate(b)
		return g, nil
	}
	if b == nil || b.isZero() {
		g, _ := canonicalGaussianAssociate(a)
		return g, nil
	}
	r0 := cloneGaussianInteger(a)
	r1 := cloneGaussianInteger(b)
	for !r1.isZero() {
		_, r, err := gaussianDivMod(r0, r1)
		if err != nil {
			return nil, err
		}
		r0, r1 = r1, r
	}
	g, _ := canonicalGaussianAssociate(r0)
	return g, nil
}

func gaussianXGCD(a, b *gaussianInteger) (*gaussianInteger, *gaussianInteger, *gaussianInteger, error) {
	if (a == nil || a.isZero()) && (b == nil || b.isZero()) {
		return nil, nil, nil, fmt.Errorf("gaussian_xgcd(0, 0) is undefined")
	}
	oldR := cloneGaussianInteger(a)
	r := cloneGaussianInteger(b)
	oldS := cloneGaussianInteger(gaussianOne)
	s := cloneGaussianInteger(gaussianZero)
	oldT := cloneGaussianInteger(gaussianZero)
	t := cloneGaussianInteger(gaussianOne)

	for !r.isZero() {
		q, rem, err := gaussianDivMod(oldR, r)
		if err != nil {
			return nil, nil, nil, err
		}
		oldR, r = r, rem
		oldS, s = s, oldS.sub(q.mul(s))
		oldT, t = t, oldT.sub(q.mul(t))
	}
	g, unit := canonicalGaussianAssociate(oldR)
	return g, unit.mul(oldS), unit.mul(oldT), nil
}

func parseGaussianInteger(expr, what string) (*gaussianInteger, error) {
	cc, err := parseStandaloneComplexConst(expr)
	if err != nil {
		return nil, err
	}
	re, err := extractStandaloneIntegerExpr(cc.Re, what+" real part")
	if err != nil {
		return nil, err
	}
	im, err := extractStandaloneIntegerExpr(cc.Im, what+" imaginary part")
	if err != nil {
		return nil, err
	}
	return &gaussianInteger{Re: re, Im: im}, nil
}

func extractStandaloneIntegerExpr(expr ast.Expr, what string) (*big.Int, error) {
	rat, ok := evalNumericRat(expr)
	if !ok || rat == nil || !rat.IsInt() {
		return nil, fmt.Errorf("%s must be an exact integer", what)
	}
	return new(big.Int).Set(rat.Num()), nil
}

func formatGaussianInteger(z *gaussianInteger) string {
	if z == nil || z.isZero() {
		return "0"
	}
	if z.Im.Sign() == 0 {
		return z.Re.String()
	}
	imagAbs := new(big.Int).Abs(new(big.Int).Set(z.Im))
	imagTerm := "i"
	if imagAbs.Cmp(big.NewInt(1)) != 0 {
		imagTerm = imagAbs.String() + "*i"
	}
	if z.Re.Sign() == 0 {
		if z.Im.Sign() < 0 {
			return "-" + imagTerm
		}
		return imagTerm
	}
	sign := " + "
	if z.Im.Sign() < 0 {
		sign = " - "
	}
	return z.Re.String() + sign + imagTerm
}

// GaussianNormString returns the Euclidean norm N(a+bi)=a^2+b^2 in Z[i].
func GaussianNormString(expr string) (string, error) {
	z, err := parseGaussianInteger(expr, "gaussian_norm argument")
	if err != nil {
		return "", err
	}
	return z.norm().String(), nil
}

// GaussianUnitsString returns the units of Z[i].
func GaussianUnitsString() (string, error) {
	return "[1, -1, i, -i]", nil
}

// GaussianDivString computes Gaussian integer quotient and remainder in Z[i].
func GaussianDivString(aExpr, bExpr string) (*GaussianDivStringResult, error) {
	a, err := parseGaussianInteger(aExpr, "gaussian_div dividend")
	if err != nil {
		return nil, err
	}
	b, err := parseGaussianInteger(bExpr, "gaussian_div divisor")
	if err != nil {
		return nil, err
	}
	q, r, err := gaussianDivMod(a, b)
	if err != nil {
		return nil, err
	}
	return &GaussianDivStringResult{
		Quotient:  formatGaussianInteger(q),
		Remainder: formatGaussianInteger(r),
	}, nil
}

// GaussianGCDString computes a deterministic gcd in Z[i].
func GaussianGCDString(aExpr, bExpr string) (string, error) {
	a, err := parseGaussianInteger(aExpr, "gaussian_gcd first argument")
	if err != nil {
		return "", err
	}
	b, err := parseGaussianInteger(bExpr, "gaussian_gcd second argument")
	if err != nil {
		return "", err
	}
	g, err := gaussianGCD(a, b)
	if err != nil {
		return "", err
	}
	return formatGaussianInteger(g), nil
}

// GaussianXGCDString computes a deterministic extended gcd in Z[i].
func GaussianXGCDString(aExpr, bExpr string) (*XGCDStringResult, error) {
	a, err := parseGaussianInteger(aExpr, "gaussian_xgcd first argument")
	if err != nil {
		return nil, err
	}
	b, err := parseGaussianInteger(bExpr, "gaussian_xgcd second argument")
	if err != nil {
		return nil, err
	}
	g, s, t, err := gaussianXGCD(a, b)
	if err != nil {
		return nil, err
	}
	return &XGCDStringResult{
		GCD: formatGaussianInteger(g),
		S:   formatGaussianInteger(s),
		T:   formatGaussianInteger(t),
	}, nil
}

// QuadraticImaginaryNormString returns N(a+b*sqrt(-d)) = a^2 + d*b^2 for the
// chapter's standard quadratic-imaginary rings.
func QuadraticImaginaryNormString(aExpr, bExpr, dExpr string) (string, error) {
	a, err := parseIntBigExpr(aExpr, "quadratic_imaginary_norm a")
	if err != nil {
		return "", err
	}
	b, err := parseIntBigExpr(bExpr, "quadratic_imaginary_norm b")
	if err != nil {
		return "", err
	}
	d, err := parsePositiveIntBigExpr(dExpr, "quadratic_imaginary_norm d")
	if err != nil {
		return "", err
	}
	a2 := new(big.Int).Mul(new(big.Int).Set(a), a)
	b2 := new(big.Int).Mul(new(big.Int).Set(b), b)
	b2.Mul(b2, d)
	return new(big.Int).Add(a2, b2).String(), nil
}
