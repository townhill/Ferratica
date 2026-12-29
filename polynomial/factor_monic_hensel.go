package polynomial

import (
	"math/big"
	"sort"
)

// Factorization of a monic squarefree polynomial over Q(p_1, ..., p_r) by Hensel lifting
// (Ferratica-zm7jq).
//
// Source: von zur Gathen and Gerhard, Modern Computer Algebra, Algorithm 15.22 (bivariate factorization,
// prime power version) with Theorem 15.14 (uniqueness of Hensel lifting). Both are stated for one ring
// element p. Several parameters reduce to one: write p_j = u_j + y*e_j for a rational point u and lift
// modulo powers of y in R[z] with R = Q[e_1, ..., e_r][y]. The part of degree k in y is the part of total
// degree k in e, so the lift goes degree by degree in e and y is never written.
//
// For P in Q[p][z], monic in z, and a point u at which P(z, u) is squarefree:
//
//   - P(z, u) = h_1*...*h_s with h_i irreducible over Q lifts to P = g_1*...*g_s modulo degree D+1 in e,
//     with g_i monic in z and D the total degree of P in e. The h_i are coprime over Q, so the hypothesis
//     s*g + t*h = 1 mod y of Theorem 15.14 holds.
//   - A monic factor G of P has coefficients in Q[p] (Gauss's lemma), total degree at most D, and G(z, u)
//     is a product of some of the h_i. By uniqueness G is the product of the same g_i cut at degree D.
//   - A product g of some g_i and the product h of the others, both cut at degree D, are factors of P
//     exactly when deg g + deg h = D (step 9): g*h - P then has degree at most D and is 0 modulo degree
//     D+1. P is monic, so the correction by leading coefficients is not needed.
//
// Subsets that contain a fixed g_i are tried by increasing size, so the first hit is irreducible, and when
// no proper subset hits, what is left is irreducible.
//
// CLAUDE.md §7 override: henselWorkLimit, henselSubsetLimit and henselPoints are hang guards. Past them
// the polynomial is reported as not factored, never as irreducible.

const (
	henselWorkLimit   = 1 << 22 // products of two rational numbers
	henselSubsetLimit = 1 << 12
	henselPoints      = 12 // points tried
	henselGoodPoints  = 3  // points compared, to keep the one with the fewest factors
)

// henselGraded is a polynomial in z over Q[e], by total degree in e and then by exponent vector: the value is
// the list of coefficients in z.
type henselGraded []map[string][]*big.Rat

type henselLift struct {
	names []string
	work  int
}

// factorMonicSquarefreeByHensel returns the monic irreducible factors of the monic polynomial p over the
// field of rational functions in the symbols of its coefficients. ok is false when p was not factored,
// which includes every p that is not squarefree. repeated is then true when no point tried had a squarefree
// image: p may have a multiple factor, and nothing else is a reason to look for one.
func factorMonicSquarefreeByHensel(p *PolyOverField) (factors []*PolyOverField, ok, repeated bool) {
	n := p.Degree()
	whole, err := polyOverFieldToRationalFuncMultivariate(p)
	if err != nil || whole == nil || n < 1 {
		return nil, false, false
	}
	cleared, err := polyMVToPolyOverFieldByVar(whole.Num, p.Var)
	if err != nil || cleared.Degree() != n {
		return nil, false, false
	}
	lead := cleared.LeadingCoeff()
	lift := &henselLift{}
	coeffs, ok := lift.monicCoefficients(cleared, n)
	if !ok {
		return nil, false, false
	}
	point, images, ok := lift.choosePoint(coeffs)
	if !ok {
		return nil, false, true
	}
	if len(images) == 1 {
		return []*PolyOverField{p}, true, false
	}
	target, ok := lift.shifted(coeffs, point)
	if !ok {
		return nil, false, false
	}
	lifted, ok := lift.liftFactors(target, images)
	if !ok {
		return nil, false, false
	}
	found, ok := lift.recombine(lifted, len(target)-1)
	if !ok {
		return nil, false, false
	}
	for _, g := range found {
		factors = append(factors, lift.unshifted(g, point, lead, p.Var))
	}
	sort.SliceStable(factors, func(i, j int) bool { return factors[i].Degree() < factors[j].Degree() })
	return factors, true, false
}

// monicCoefficients returns the coefficients below z^n of lead^(n-1)*cleared(z/lead) =
// z^n + sum c_i*lead^(n-1-i)*z^i, which lie in Q[p]. The products are charged before they are formed:
// with several denominators in p, lead^(n-1) alone can have millions of terms.
func (l *henselLift) monicCoefficients(cleared *PolyOverField, n int) ([]*spPoly, bool) {
	gens := newSpGens()
	read := func(i int) (*spPoly, bool) {
		c := coeffAtPolyOverField(cleared, i).Simplify()
		if !c.Den.IsOne() {
			return nil, false
		}
		out, err := spFromPolyMV(c.Num, gens)
		return out, err == nil
	}
	times := func(a, b *spPoly) (*spPoly, bool) {
		if l.work += len(a.terms) * len(b.terms); l.work > henselWorkLimit {
			return nil, false
		}
		out, err := a.mul(b)
		return out, err == nil
	}
	lead, ok := read(n)
	if !ok {
		return nil, false
	}
	power := spConst(big.NewRat(1, 1))
	coeffs := make([]*spPoly, n)
	for i := n - 1; i >= 0; i-- {
		c, ok := read(i)
		if !ok {
			return nil, false
		}
		if coeffs[i], ok = times(c, power); !ok {
			return nil, false
		}
		if i > 0 {
			if power, ok = times(power, lead); !ok {
				return nil, false
			}
		}
	}
	l.names = gens.names
	return coeffs, true
}

// choosePoint returns a point at which z^n + sum coeffs[i]*z^i is squarefree, with its monic irreducible
// factors there: the point with the fewest factors among the first few.
func (l *henselLift) choosePoint(coeffs []*spPoly) (best []*big.Rat, factors [][]*big.Rat, ok bool) {
	good := 0
	for try := 0; try < henselPoints && good < henselGoodPoints; try++ {
		point := make([]*big.Rat, len(l.names))
		for j := range point {
			value := 0 // the origin first: it keeps the shifted polynomial sparse
			if try > 0 {
				value = ((j+1)*(5*try+2)+j*j*3)%29 - 14
			}
			point[j] = big.NewRat(int64(value), 1)
		}
		image := make([]*big.Rat, len(coeffs)+1)
		for i, c := range coeffs {
			image[i] = henselValue(c, point)
		}
		image[len(coeffs)] = big.NewRat(1, 1)
		derivative := ratPolyDerivative(image)
		if _, coprime := dsRPInverse(derivative, image); !coprime {
			continue
		}
		parts, certified := henselImageFactors(image)
		if !certified {
			continue
		}
		good++
		if !ok || len(parts) < len(factors) {
			best, factors, ok = point, parts, true
		}
		if len(factors) == 1 {
			break
		}
	}
	return best, factors, ok
}

func henselValue(p *spPoly, point []*big.Rat) *big.Rat {
	sum := new(big.Rat)
	for key, c := range p.terms {
		term := new(big.Rat).SetFrac(c, p.den)
		idx, exp := spKeyPairs(key)
		for j, gi := range idx {
			for k := 0; k < exp[j]; k++ {
				term.Mul(term, point[gi])
			}
		}
		sum.Add(sum, term)
	}
	return sum
}

// henselImageFactors returns the monic irreducible factors of a squarefree monic image, certified.
func henselImageFactors(image []*big.Rat) ([][]*big.Rat, bool) {
	whole := dsRPPrimitive(image)
	ints := make([]*big.Int, len(whole))
	for i, c := range whole {
		ints[i] = c.Num()
	}
	parts, err := factorIntegerUnivariateCertified(ints)
	if err != nil {
		return nil, false
	}
	out := make([][]*big.Rat, len(parts))
	degree := 0
	for i, part := range parts {
		out[i] = make([]*big.Rat, len(part))
		for j, c := range part {
			out[i][j] = new(big.Rat).SetFrac(c, part[len(part)-1])
		}
		degree += len(part) - 1
	}
	return out, degree == len(image)-1
}

// shifted writes z^n + sum coeffs[i]*z^i in e = p - point.
func (l *henselLift) shifted(coeffs []*spPoly, point []*big.Rat) (henselGraded, bool) {
	out := henselGraded{}
	add := func(exponents []int, i int, c *big.Rat) bool {
		total := 0
		key := make([]byte, len(exponents))
		for j, e := range exponents {
			if e > 255 {
				return false
			}
			total += e
			key[j] = byte(e)
		}
		for len(out) <= total {
			out = append(out, map[string][]*big.Rat{})
		}
		out[total][string(key)] = dsRPAdd(out[total][string(key)], dsRPMonomial(c, i))
		return true
	}
	if !add(make([]int, len(point)), len(coeffs), big.NewRat(1, 1)) {
		return nil, false
	}
	for i, p := range coeffs {
		for key, c := range p.terms {
			idx, exp := spKeyPairs(key)
			full := make([]int, len(point))
			for j, gi := range idx {
				full[gi] = exp[j]
			}
			var expand func(j int, exponents []int, c *big.Rat) bool
			expand = func(j int, exponents []int, c *big.Rat) bool {
				if l.work++; l.work > henselWorkLimit {
					return false
				}
				if j == len(point) {
					return add(exponents, i, c)
				}
				for k := full[j]; k >= 0; k-- { // binomial(full, k) * e^k * u^(full-k)
					term := new(big.Rat).SetInt(new(big.Int).Binomial(int64(full[j]), int64(k)))
					for m := k; m < full[j]; m++ {
						term.Mul(term, point[j])
					}
					if term.Sign() == 0 {
						continue
					}
					exponents[j] = k
					if !expand(j+1, exponents, term.Mul(term, c)) {
						return false
					}
				}
				exponents[j] = 0
				return true
			}
			if !expand(0, make([]int, len(point)), new(big.Rat).SetFrac(c, p.den)) {
				return nil, false
			}
		}
	}
	return henselTrim(out), true
}

// henselTrim drops zero entries and the empty top degrees.
func henselTrim(g henselGraded) henselGraded {
	for _, level := range g {
		for key, c := range level {
			if len(dsRPTrim(c)) == 0 {
				delete(level, key)
			}
		}
	}
	for len(g) > 1 && len(g[len(g)-1]) == 0 {
		g = g[:len(g)-1]
	}
	return g
}

// productLevel returns the part of a*b of total degree k. ok is false past the work limit.
func (l *henselLift) productLevel(a, b henselGraded, k int) (map[string][]*big.Rat, bool) {
	out := map[string][]*big.Rat{}
	for i := 0; i <= k && i < len(a); i++ {
		if k-i >= len(b) {
			continue
		}
		for ka, ca := range a[i] {
			for kb, cb := range b[k-i] {
				if l.work += len(ca) * len(cb); l.work > henselWorkLimit {
					return nil, false
				}
				key := make([]byte, len(ka))
				for j := range key {
					sum := int(ka[j]) + int(kb[j])
					if sum > 255 {
						return nil, false
					}
					key[j] = byte(sum)
				}
				out[string(key)] = dsRPAdd(out[string(key)], dsRPMul(ca, cb))
			}
		}
	}
	return out, true
}

// liftFactors lifts target(e = 0) = images[0]*images[1]*... to a factorization of target modulo total
// degree len(target) in e. At degree k the corrections c_i of the factors solve
// sum c_i*prod_{l != i} images[l] = E_k with deg_z c_i < deg_z images[i], that is
// c_i = E_k * (prod_{l != i} images[l])^{-1} mod images[i].
func (l *henselLift) liftFactors(target henselGraded, images [][]*big.Rat) ([]henselGraded, bool) {
	origin := string(make([]byte, len(l.names)))
	factors := make([]henselGraded, len(images))
	inverses := make([][]*big.Rat, len(images))
	for i, image := range images {
		others := dsRPInt(1)
		for j, other := range images {
			if j != i {
				others = dsRPMul(others, other)
			}
		}
		inverse, ok := dsRPInverse(others, image)
		if !ok {
			return nil, false
		}
		inverses[i] = inverse
		factors[i] = henselGraded{{origin: image}}
	}
	// partial[i] = factors[0]*...*factors[i], known up to the degree lifted so far.
	partial := make([]henselGraded, len(images))
	level := func(k int) bool {
		for i := range factors {
			part := factors[i][k]
			if i > 0 {
				var ok bool
				if part, ok = l.productLevel(partial[i-1], factors[i], k); !ok {
					return false
				}
			}
			partial[i] = append(partial[i][:k:k], part)
		}
		return true
	}
	if !level(0) {
		return nil, false
	}
	last := len(factors) - 1
	for k := 1; k < len(target); k++ {
		for i := range factors {
			factors[i] = append(factors[i], map[string][]*big.Rat{})
		}
		if !level(k) {
			return nil, false
		}
		errorTerm := map[string][]*big.Rat{}
		for key, c := range target[k] {
			errorTerm[key] = c
		}
		for key, c := range partial[last][k] {
			errorTerm[key] = dsRPAdd(errorTerm[key], dsRPNeg(c))
		}
		for key, c := range errorTerm {
			if c = dsRPTrim(c); len(c) == 0 {
				continue
			}
			for i, image := range images {
				if correction := dsRPRem(dsRPMul(c, inverses[i]), image); len(correction) > 0 {
					factors[i][k][key] = correction
				}
			}
		}
		if !level(k) {
			return nil, false
		}
	}
	return factors, true
}

// truncatedProduct multiplies the factors and cuts the product at total degree degree.
func (l *henselLift) truncatedProduct(factors []henselGraded, degree int) (henselGraded, bool) {
	product := factors[0]
	if len(product) > degree+1 {
		product = product[:degree+1]
	}
	for _, f := range factors[1:] {
		next := make(henselGraded, degree+1)
		for k := range next {
			var ok bool
			if next[k], ok = l.productLevel(product, f, k); !ok {
				return nil, false
			}
		}
		product = next
	}
	return henselTrim(henselClone(product)), true
}

func henselClone(g henselGraded) henselGraded {
	out := make(henselGraded, len(g))
	for k, level := range g {
		out[k] = make(map[string][]*big.Rat, len(level))
		for key, c := range level {
			out[k][key] = c
		}
	}
	return out
}

// recombine is steps 5 to 11 of Algorithm 15.22 for a monic polynomial of total degree degree in e.
func (l *henselLift) recombine(lifted []henselGraded, degree int) ([]henselGraded, bool) {
	var found []henselGraded
	subsets := 0
	for len(lifted) > 0 {
		var factor, rest henselGraded
		var used []bool
		for size := 0; size < len(lifted)-1 && factor == nil; size++ { // lifted[0] and size others
			choice := make([]int, size)
			var try func(at, from int) bool // false past a limit
			try = func(at, from int) bool {
				if at < size {
					for i := from; i < len(lifted) && factor == nil; i++ {
						choice[at] = i
						if !try(at+1, i+1) {
							return false
						}
					}
					return true
				}
				if subsets++; subsets > henselSubsetLimit {
					return false
				}
				in := make([]bool, len(lifted))
				in[0] = true
				for _, i := range choice {
					in[i] = true
				}
				var inside, outside []henselGraded
				for i, f := range lifted {
					if in[i] {
						inside = append(inside, f)
					} else {
						outside = append(outside, f)
					}
				}
				g, okG := l.truncatedProduct(inside, degree)
				h, okH := l.truncatedProduct(outside, degree)
				if !okG || !okH {
					return false
				}
				if (len(g)-1)+(len(h)-1) == degree {
					factor, rest, used = g, h, in
				}
				return true
			}
			if !try(0, 1) {
				return nil, false
			}
		}
		if factor == nil {
			whole, ok := l.truncatedProduct(lifted, degree)
			if !ok {
				return nil, false
			}
			return append(found, whole), true
		}
		found = append(found, factor)
		var left []henselGraded
		for i, f := range lifted {
			if !used[i] {
				left = append(left, f)
			}
		}
		lifted, degree = left, len(rest)-1
	}
	return found, true
}

// unshifted returns g(lead*z)/lead^deg(g) in the original parameters e = p - point.
func (l *henselLift) unshifted(g henselGraded, point []*big.Rat, lead *RationalFunc, variable string) *PolyOverField {
	byDegree := map[int]*PolyMV{}
	degree := 0
	for _, level := range g {
		for key, coeffs := range level {
			monomial := polyOne
			for j, name := range l.names {
				base := NewPolyVar(name).Sub(NewPolyConst(point[j]))
				for k := 0; k < int(key[j]); k++ {
					monomial = monomial.Mul(base)
				}
			}
			for i, c := range coeffs {
				if c.Sign() == 0 {
					continue
				}
				if byDegree[i] == nil {
					byDegree[i] = polyZero
				}
				byDegree[i] = byDegree[i].Add(monomial.Mul(NewPolyConst(c)))
				if i > degree {
					degree = i
				}
			}
		}
	}
	out := NewPolyOverFieldZero()
	for i, c := range byDegree {
		coefficient := NewRationalFunc(c, polyOne).Div(rationalFuncPow(lead, degree-i)).Simplify()
		if !coefficient.IsZero() {
			out = out.Add(NewPolyOverFieldMonomial(variable, coefficient, i))
		}
	}
	return out
}
