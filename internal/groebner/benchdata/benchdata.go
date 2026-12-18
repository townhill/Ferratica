// Package benchdata holds the 16 polynomial systems of casbench bench G and the digests of their
// reduced Gröbner bases, as a test oracle for the groebner engines.
//
// The systems are the strings of casbench G_groebner/inputs.jl. The reference digests are those
// that msolve and Groebner.jl both returned (results/giac-bench/G_groebner_msolve.tsv and
// G_groebner_groebner.tsv agree on all 32 cases). Digest reproduces casbench's basis_digest
// (lib/poly.jl): every element monic, terms in decreasing degrevlex order printed as
// "c·e1,e2,...", rational coefficients as Julia prints them ("n//d", "1//1" for one), elements
// sorted by decreasing leading monomial, joined by newlines; the first 12 hex digits of the SHA-1.
//
// The degrevlex order of the digest is fixed whatever order a basis was computed in: casbench
// only computes degrevlex bases.
package benchdata

import (
	"crypto/sha1"
	_ "embed"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

//go:embed bench_g.json
var benchJSON []byte

// Prime is the modulus of the GF(p) cases.
const Prime = 1073741827

// Ref is the reference result of one case: the number of elements, the largest total degree of a
// leading monomial, the total number of terms and the digest.
type Ref struct {
	K      int    `json:"k"`
	MaxDeg int    `json:"maxdeg"`
	Terms  int    `json:"terms"`
	SHA    string `json:"sha"`
}

// System is one benchmark system with its two reference results.
type System struct {
	Name  string   `json:"name"`
	Vars  []string `json:"vars"`
	Polys []string `json:"polys"`
	Q     Ref      `json:"q"`
	GFp   Ref      `json:"gfp"`
}

// Systems returns the 16 systems, in casbench order.
func Systems() []System {
	var d struct {
		Prime   int64    `json:"prime"`
		Systems []System `json:"systems"`
	}
	if err := json.Unmarshal(benchJSON, &d); err != nil {
		panic(fmt.Sprintf("benchdata: %v", err))
	}
	if d.Prime != Prime || len(d.Systems) != 16 {
		panic("benchdata: unexpected bench_g.json")
	}
	return d.Systems
}

// Term is one term of a parsed polynomial: an exponent vector and a rational coefficient.
type Term struct {
	Exps  []int
	Coeff *big.Rat
}

// Parse reads an expanded polynomial: a signed sum of terms, each a product of integers,
// fractions (written a//b or a/b) and powers var^k of the given variables. Like terms are
// combined and zero terms dropped. The terms come back in no particular order.
func Parse(s string, vars []string) ([]Term, error) {
	p := parser{src: strings.ReplaceAll(s, "//", "/"), orig: s, index: make(map[string]int, len(vars)), nvars: len(vars)}
	for i, v := range vars {
		p.index[v] = i
	}
	return p.sum()
}

type parser struct {
	src, orig string
	i         int
	index     map[string]int
	nvars     int
}

func (p *parser) skip() {
	for p.i < len(p.src) && p.src[p.i] == ' ' {
		p.i++
	}
}

func (p *parser) integer() (*big.Int, error) {
	j := p.i
	for p.i < len(p.src) && p.src[p.i] >= '0' && p.src[p.i] <= '9' {
		p.i++
	}
	if j == p.i {
		return nil, fmt.Errorf("benchdata: expected a number at %d in %q", j, p.orig)
	}
	n, _ := new(big.Int).SetString(p.src[j:p.i], 10)
	return n, nil
}

func isIdentByte(c byte) bool {
	return c == '_' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9'
}

// factor multiplies coeff or exps by one factor: a number, a fraction or a power of a variable.
func (p *parser) factor(coeff *big.Rat, exps []int) error {
	if c := p.src[p.i]; c >= '0' && c <= '9' {
		num, err := p.integer()
		if err != nil {
			return err
		}
		r := new(big.Rat).SetInt(num)
		if p.i < len(p.src) && p.src[p.i] == '/' {
			p.i++
			den, err := p.integer()
			if err != nil {
				return err
			}
			if den.Sign() == 0 {
				return fmt.Errorf("benchdata: zero denominator in %q", p.orig)
			}
			r.SetFrac(num, den)
		}
		coeff.Mul(coeff, r)
		return nil
	}
	j := p.i
	for p.i < len(p.src) && isIdentByte(p.src[p.i]) {
		p.i++
	}
	v, ok := p.index[p.src[j:p.i]]
	if !ok {
		return fmt.Errorf("benchdata: unknown symbol %q in %q", p.src[j:p.i], p.orig)
	}
	k := 1
	if p.i < len(p.src) && p.src[p.i] == '^' {
		p.i++
		n, err := p.integer()
		if err != nil {
			return err
		}
		k = int(n.Int64())
	}
	exps[v] += k
	return nil
}

func (p *parser) sum() ([]Term, error) {
	acc := map[string]*Term{}
	var order []string
	for first := true; ; first = false {
		p.skip()
		if p.i >= len(p.src) {
			break
		}
		sign := int64(1)
		switch {
		case p.src[p.i] == '+' && !first:
			p.i++
		case p.src[p.i] == '-':
			sign = -1
			p.i++
		case !first:
			return nil, fmt.Errorf("benchdata: expected + or - at %d in %q", p.i, p.orig)
		}
		coeff, exps := big.NewRat(sign, 1), make([]int, p.nvars)
		for {
			p.skip()
			if p.i >= len(p.src) {
				return nil, fmt.Errorf("benchdata: unexpected end of %q", p.orig)
			}
			if err := p.factor(coeff, exps); err != nil {
				return nil, err
			}
			p.skip()
			if p.i < len(p.src) && p.src[p.i] == '*' {
				p.i++
				continue
			}
			break
		}
		key := fmt.Sprint(exps)
		if t, ok := acc[key]; ok {
			t.Coeff.Add(t.Coeff, coeff)
		} else {
			acc[key] = &Term{Exps: exps, Coeff: coeff}
			order = append(order, key)
		}
	}
	var out []Term
	for _, key := range order {
		if t := acc[key]; t.Coeff.Sign() != 0 {
			out = append(out, *t)
		}
	}
	return out, nil
}

// DegRevLexLess reports a < b in degrevlex with x_1 > x_2 > ... (casbench's degrevlex_lt).
func DegRevLexLess(a, b []int) bool {
	da, db := 0, 0
	for i := range a {
		da += a[i]
		db += b[i]
	}
	if da != db {
		return da < db
	}
	for i := len(a) - 1; i >= 0; i-- {
		if a[i] != b[i] {
			return a[i] > b[i]
		}
	}
	return false
}

// Summary is what casbench records for a basis.
type Summary struct {
	K, MaxDeg, Terms int
	SHA              string
}

// Matches reports whether the summary equals the reference.
func (s Summary) Matches(r Ref) bool {
	return s.K == r.K && s.MaxDeg == r.MaxDeg && s.Terms == r.Terms && s.SHA == r.SHA
}

func (s Summary) String() string {
	return fmt.Sprintf("k=%d maxdeg=%d terms=%d sha=%s", s.K, s.MaxDeg, s.Terms, s.SHA)
}

// reduceMod returns c modulo the prime p as an integer in [0, p).
func reduceMod(c *big.Rat, p *big.Int) (*big.Int, error) {
	d := new(big.Int).Mod(c.Denom(), p)
	if d.Sign() == 0 {
		return nil, fmt.Errorf("benchdata: a denominator is divisible by %s", p)
	}
	n := new(big.Int).Mod(c.Num(), p)
	n.Mul(n, d.ModInverse(d, p))
	return n.Mod(n, p), nil
}

// canonical returns the monic polynomial's casbench text and its leading exponents, or ok false
// for the zero polynomial.
func canonical(f []Term, p *big.Int) (text string, lead []int, ok bool, err error) {
	type term struct {
		exps []int
		c    *big.Rat
	}
	ts := make([]term, 0, len(f))
	for _, t := range f {
		c := new(big.Rat).Set(t.Coeff)
		if p != nil {
			n, err := reduceMod(c, p)
			if err != nil {
				return "", nil, false, err
			}
			c.SetInt(n)
		}
		if c.Sign() != 0 {
			ts = append(ts, term{t.Exps, c})
		}
	}
	if len(ts) == 0 {
		return "", nil, false, nil
	}
	sort.Slice(ts, func(a, b int) bool { return DegRevLexLess(ts[b].exps, ts[a].exps) })
	var lcInv *big.Int
	if p != nil {
		lcInv = new(big.Int).ModInverse(ts[0].c.Num(), p)
	}
	lc := new(big.Rat).Set(ts[0].c)
	var b strings.Builder
	for k, t := range ts {
		if k > 0 {
			b.WriteString(" + ")
		}
		if p != nil {
			n := new(big.Int).Mul(t.c.Num(), lcInv)
			b.WriteString(n.Mod(n, p).String())
		} else {
			c := new(big.Rat).Quo(t.c, lc)
			b.WriteString(c.Num().String() + "//" + c.Denom().String())
		}
		b.WriteString("·")
		for v, e := range t.exps {
			if v > 0 {
				b.WriteString(",")
			}
			b.WriteString(strconv.Itoa(e))
		}
	}
	return b.String(), ts[0].exps, true, nil
}

// Digest summarizes a basis given as polynomials of terms. p == 0 means Q; otherwise the
// coefficients are reduced modulo the prime p (they must then have denominators prime to p).
// Every element is made monic first, as casbench does.
func Digest(basis [][]Term, p int64) (Summary, error) {
	var P *big.Int
	if p != 0 {
		P = big.NewInt(p)
	}
	type canon struct {
		lead []int
		text string
	}
	var polys []canon
	sum := Summary{}
	for _, f := range basis {
		text, lead, ok, err := canonical(f, P)
		if err != nil {
			return Summary{}, err
		}
		if !ok {
			continue
		}
		d := 0
		for _, e := range lead {
			d += e
		}
		sum.MaxDeg = max(sum.MaxDeg, d)
		sum.Terms += strings.Count(text, "·")
		polys = append(polys, canon{lead, text})
	}
	sort.SliceStable(polys, func(a, b int) bool { return DegRevLexLess(polys[b].lead, polys[a].lead) })
	texts := make([]string, len(polys))
	for i, c := range polys {
		texts[i] = c.text
	}
	h := sha1.Sum([]byte(strings.Join(texts, "\n")))
	sum.K = len(polys)
	sum.SHA = hex.EncodeToString(h[:])[:12]
	return sum, nil
}

// DigestStrings parses a printed basis and summarizes it (see Digest).
func DigestStrings(basis []string, vars []string, p int64) (Summary, error) {
	polys := make([][]Term, 0, len(basis))
	for _, s := range basis {
		f, err := Parse(s, vars)
		if err != nil {
			return Summary{}, err
		}
		polys = append(polys, f)
	}
	return Digest(polys, p)
}
