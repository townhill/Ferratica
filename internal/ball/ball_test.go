package ball

import (
	"fmt"
	"math"
	"math/big"
	"math/rand"
	"strings"
	"sync"
	"testing"
	"time"
)

func newTestCtx(prec uint) Ctx { return NewCtx(prec, 1<<40) }

func fromComplex(z complex128) Complex { return Complex{Float(real(z)), Float(imag(z))} }

// overlap reports that two balls have a point in common.
func overlap(a, b Real) bool {
	d := Ctx{Prec: max(a.mid.Prec(), b.mid.Prec()) + 64}.sub(a, b)
	return d.HasZero()
}

func text(a Complex) string {
	return fmt.Sprintf("%s ± %.2g, %s ± %.2g", a.Re.mid.Text('g', 25), a.Re.rad.float(), a.Im.mid.Text('g', 25), a.Im.rad.float())
}

type kernel struct {
	name string
	args string // r real, p positive, c complex, n small integer, h real order, s complex of size up to 200
	f    func(c Ctx, a []Complex) Complex
}

func one(name, args string, f func(c Ctx, z Complex) Complex) kernel {
	return kernel{name, args, func(c Ctx, a []Complex) Complex { return f(c, a[0]) }}
}

func two(name, args string, f func(c Ctx, a, b Complex) Complex) kernel {
	return kernel{name, args, func(c Ctx, a []Complex) Complex { return f(c, a[0], a[1]) }}
}

var kernels = []kernel{
	one("exp", "s", Ctx.Exp), one("log", "s", Ctx.Log), one("sqrt", "s", Ctx.Sqrt),
	one("sin", "s", Ctx.Sin), one("cos", "s", Ctx.Cos), one("tan", "s", Ctx.Tan), one("tanh", "s", Ctx.Tanh),
	one("sinh", "s", Ctx.Sinh), one("cosh", "s", Ctx.Cosh),
	one("asin", "c", Ctx.Asin), one("acos", "c", Ctx.Acos), one("atan", "c", Ctx.Atan),
	one("asinh", "c", Ctx.Asinh), one("acosh", "c", Ctx.Acosh), one("atanh", "c", Ctx.Atanh),
	two("pow", "cc", Ctx.Pow),
	one("gamma", "s", Ctx.Gamma), one("rgamma", "s", Ctx.RGamma), one("loggamma", "s", Ctx.LogGamma), one("digamma", "s", Ctx.Digamma),
	one("zeta", "s", Ctx.Zeta), two("hurwitz", "cc", Ctx.HurwitzZeta),
	{"polygamma", "nc", func(c Ctx, a []Complex) Complex { n, _ := a[0].Re.smallInt(); return c.Polygamma(n, a[1]) }},
	two("gammaupper", "cs", Ctx.GammaUpper), two("gammaupper-n", "ns", Ctx.GammaUpper), two("en", "cs", Ctx.ExpIntegralE),
	one("ei", "s", Ctx.Ei), one("li", "c", Ctx.Li), one("si", "s", Ctx.Si), one("ci", "s", Ctx.Ci), one("shi", "s", Ctx.Shi), one("chi", "s", Ctx.Chi),
	one("erf", "c", Ctx.Erf), one("erfc", "c", Ctx.Erfc), one("erfi", "c", Ctx.Erfi),
	one("fresnelc", "c", func(c Ctx, z Complex) Complex { v, _ := c.Fresnel(z); return v }),
	one("fresnels", "c", func(c Ctx, z Complex) Complex { _, v := c.Fresnel(z); return v }),
	two("polylog", "hc", Ctx.Polylog), two("polylog-n", "nc", Ctx.Polylog), two("polylog-n-large", "ns", Ctx.Polylog), two("polylog-large", "hs", Ctx.Polylog),
	two("besselj", "hs", Ctx.BesselJ), two("bessely", "hs", Ctx.BesselY), two("besseli", "hs", Ctx.BesselI), two("besselk", "hs", Ctx.BesselK),
	two("besselj-n", "ns", Ctx.BesselJ), two("bessely-n", "ns", Ctx.BesselY), two("besseli-n", "ns", Ctx.BesselI), two("besselk-n", "ns", Ctx.BesselK),
	one("lambertw", "s", Ctx.LambertW),
	one("airyai", "s", Ctx.AiryAi), one("airybi", "s", Ctx.AiryBi), one("airyai'", "s", Ctx.AiryAiPrime), one("airybi'", "s", Ctx.AiryBiPrime),
	one("airyai-small", "c", Ctx.AiryAi), two("struveh", "hs", Ctx.StruveH), one("clausen", "c", Ctx.Clausen2), one("ti2", "c", Ctx.ArctanIntegral),
	one("erfinv", "c", Ctx.ErfInv), one("erfcinv", "c", Ctx.ErfcInv), one("harmonic", "s", Ctx.Harmonic), two("beta", "cc", Ctx.Beta),
	two("sn", "cc", Ctx.JacobiSN), two("cn", "cc", Ctx.JacobiCN), two("dn", "cc", Ctx.JacobiDN),
	{"lambertwn", "ns", func(c Ctx, a []Complex) Complex { n, _ := a[0].Re.smallInt(); return c.LambertWn(n, a[1]) }},
	two("legendrep", "hc", Ctx.LegendreP), two("hermiteh", "hc", Ctx.HermiteH), two("hermiteh-n", "nc", Ctx.HermiteH),
	two("chebyshevt", "nc", Ctx.ChebyshevT), two("chebyshevu", "hc", Ctx.ChebyshevU),
	{"laguerre", "ncc", func(c Ctx, a []Complex) Complex { return c.LaguerreL(a[0], a[1], a[2]) }},
	{"gegenbauer", "ncc", func(c Ctx, a []Complex) Complex { return c.GegenbauerC(a[0], a[1], a[2]) }},
	{"jacobip", "nccc", func(c Ctx, a []Complex) Complex { return c.JacobiP(a[0], a[1], a[2], a[3]) }},
	{"1f1", "ccs", func(c Ctx, a []Complex) Complex { return c.Hypergeometric(a[:1], a[1:2], a[2]) }},
	{"hypergeometricu", "ccc", func(c Ctx, a []Complex) Complex { return c.HypergeometricU(a[0], a[1], a[2]) }},
	{"hypergeometricu-n", "cnc", func(c Ctx, a []Complex) Complex { return c.HypergeometricU(a[0], a[1], a[2]) }},
	{"hypergeometricu-nn", "nnc", func(c Ctx, a []Complex) Complex { return c.HypergeometricU(a[0], a[1], a[2]) }},
	two("parabolicu", "cc", Ctx.ParabolicU), two("parabolicv", "cc", Ctx.ParabolicV), two("parabolicd-n", "nc", Ctx.ParabolicD),
	{"2f1", "cccc", func(c Ctx, a []Complex) Complex { return c.Hypergeometric(a[:2], a[2:3], a[3]) }},
	{"2f1-large", "cccs", func(c Ctx, a []Complex) Complex { return c.Hypergeometric(a[:2], a[2:3], a[3]) }},
	{"3f2", "hhhhhc", func(c Ctx, a []Complex) Complex { return c.Hypergeometric(a[:3], a[3:5], a[5]) }},
	{"appellf1", "ccccc", func(c Ctx, a []Complex) Complex { return c.AppellF1(a[0], a[1], a[2], a[3], a[4]) }},
	{"ellipticf", "cc", func(c Ctx, a []Complex) Complex { return c.EllipticF(EllipticArgs{T: a[0], M: a[1]}) }},
	{"elliptice", "cc", func(c Ctx, a []Complex) Complex { return c.EllipticE(EllipticArgs{T: a[0], M: a[1]}) }},
	{"ellipticpi", "ccc", func(c Ctx, a []Complex) Complex { return c.EllipticPi(EllipticArgs{T: a[0], M: a[1], N: a[2]}) }},
}

// argument draws an argument of the given kind: complex, or real one time in three.
func argument(r *rand.Rand, kind rune) Complex {
	size := map[rune]float64{'c': 4, 's': 200, 'h': 6, 'n': 6}[kind]
	if kind == 's' && r.Intn(2) == 0 {
		size = 30
	}
	x := size * (2*r.Float64() - 1)
	switch kind {
	case 'n':
		return FromInt(int64(r.Intn(13) - 6))
	case 'h':
		return FromReal(Float(x))
	}
	if r.Intn(3) == 0 {
		return FromReal(Float(x))
	}
	return fromComplex(complex(x, size*(2*r.Float64()-1)))
}

// TestKernelsAgreeAcrossPrecisions evaluates every kernel at random points at several precisions. Each ball claims to hold
// the value, so all of them must meet; the methods change with the precision (series, asymptotic expansion).
func TestKernelsAgreeAcrossPrecisions(t *testing.T) {
	var wg sync.WaitGroup
	gate := make(chan struct{}, 8)
	for _, k := range kernels {
		wg.Add(1)
		go func() {
			defer wg.Done()
			gate <- struct{}{}
			defer func() { <-gate }()
			r := rand.New(rand.NewSource(int64(len(k.name)) * 77))
			start := time.Now()
			values, stopped := 0, map[string]int{}
			worst := math.Inf(1)
			for trial := range 24 {
				args := make([]Complex, 0, 6)
				for _, kind := range k.args {
					args = append(args, argument(r, kind))
				}
				var seen []Complex
				precisions := []uint{64, 128, 330}
				if trial < 2 {
					precisions = append(precisions, 1000)
				}
				for _, prec := range precisions {
					var v Complex
					if s := Catch(func() { v = k.f(newTestCtx(prec), args) }); s != nil {
						stopped[s.Reason]++
						continue
					}
					values++
					for _, u := range seen {
						if !overlap(u.Re, v.Re) || !overlap(u.Im, v.Im) {
							t.Errorf("%s: at %d bits\n  %s\nbut before\n  %s\nargs %s", k.name, prec, text(v), text(u), argText(args))
							return
						}
					}
					seen = append(seen, v)
					worst = min(worst, v.log2()-v.Re.rad.add(v.Im.rad).log2()-float64(prec))
				}
			}
			t.Logf("%-16s %3d values, %5.2fs, worst loss %.0f bits, stopped %v", k.name, values, time.Since(start).Seconds(), -worst, stopped)
		}()
	}
	wg.Wait()
}

func argText(args []Complex) string {
	out := ""
	for _, a := range args {
		out += fmt.Sprint(a.approx(), " ")
	}
	return out
}

func TestConstants(t *testing.T) {
	c := newTestCtx(400)
	for name, tc := range map[string]struct {
		got  Real
		want string
	}{
		"pi":    {c.Pi(), "3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798"},
		"e":     {c.E(), "2.71828182845904523536028747135266249775724709369995957496696762772407663035354759457138217852516642743"},
		"gamma": {c.EulerGamma(), "0.577215664901532860606512090082402431042159335939923598805767234884867726777664670936947063291746749515"},
		"log2":  {c.log2(), "0.693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996418687542"},
	} {
		want, _, err := big.ParseFloat(tc.want, 10, 500, big.ToNearestEven)
		if err != nil {
			t.Fatal(err)
		}
		d := new(big.Float).Sub(want, tc.got.mid)
		if e := d.MantExp(nil); e > -330 {
			t.Errorf("%s: %s", name, tc.got.mid.Text('g', 100))
		}
	}
}

// TestDecimal: the digits that Decimal counts are those of every number in the ball.
func TestDecimal(t *testing.T) {
	c := NewCtx(200, 1<<40)
	near := func(text string, radius float64) Real {
		x, _, err := big.ParseFloat(text, 10, 200, big.ToNearestEven)
		if err != nil {
			t.Fatal(err)
		}
		return Real{mid: x, rad: magFloat(radius)}
	}
	for _, tc := range []struct {
		a       Real
		digits  int
		text    string
		certain int
	}{
		{Int(0), 5, "0.0", 5},
		{Int(120), 5, "1.2000e+02", 5},
		{near("1.5", 0), 1, "2e+00", 1},
		{near("1.23456789", 1e-30), 5, "1.2346e+00", 5},
		{near("0.5", 1), 5, "5.0000e-01", 0},
	} {
		text, certain := c.Decimal(tc.a, tc.digits)
		if text != tc.text || certain != tc.certain {
			t.Errorf("%v to %d digits: %s, %d; want %s, %d", tc.a.mid, tc.digits, text, certain, tc.text, tc.certain)
		}
	}
	// random balls: both ends, rounded alike, share the digits that are counted
	rng := rand.New(rand.NewSource(5))
	for range 20000 {
		mid := new(big.Float).SetPrec(200).SetFloat64((2*rng.Float64() - 1) * math.Pow(10, float64(rng.Intn(9)-4)))
		if rng.Intn(3) == 0 { // next to a carry
			mid.SetFloat64(math.Pow(10, float64(rng.Intn(5)-2)) * (1 - math.Pow(10, -float64(rng.Intn(9)+1))))
		}
		size, _ := mid.Float64()
		a := Real{mid: mid, rad: magFloat(math.Abs(size) * math.Pow(10, -float64(rng.Intn(12))))}
		digits := 1 + rng.Intn(12)
		text, certain := c.Decimal(a, digits)
		if certain > digits || certain < 0 {
			t.Fatalf("%v +- %v: %d of %d digits", mid, a.rad, certain, digits)
		}
		if certain == 0 {
			continue
		}
		low, high, _ := a.Ends()
		for _, end := range []*big.Float{low, high} {
			if got := end.Text('e', digits-1); !sharesDigits(text, got, certain) {
				t.Fatalf("%v +- %v: %s with %d digits, but an end is %s", mid, a.rad, text, certain, got)
			}
		}
	}
}

func sharesDigits(a, b string, n int) bool {
	ma, ea, _ := strings.Cut(a, "e")
	mb, eb, _ := strings.Cut(b, "e")
	if ea != eb {
		return false
	}
	for i := 0; n > 0; i++ {
		if i >= len(ma) || i >= len(mb) || ma[i] != mb[i] {
			return false
		}
		if ma[i] >= '0' && ma[i] <= '9' {
			n--
		}
	}
	return true
}

// TestRoots: the product of z - root is the polynomial, and the real roots are real.
func TestRoots(t *testing.T) {
	rng := rand.New(rand.NewSource(11))
	for trial := range 200 {
		c := NewCtx(160, 1<<44)
		n := 1 + rng.Intn(7)
		coefficients := make([]Complex, n+1)
		for i := range coefficients {
			coefficients[i] = FromInt(int64(rng.Intn(21) - 10))
			if trial%3 == 0 {
				coefficients[i].Im = Int(int64(rng.Intn(21) - 10))
			}
		}
		if coefficients[n].IsZero() {
			coefficients[n] = FromInt(3)
		}
		var roots []Complex
		if stopped := Catch(func() { roots = c.Roots(coefficients) }); stopped != nil {
			if stopped.Kind != Precision { // a double root cannot be separated
				t.Errorf("trial %d: %v", trial, stopped.Reason)
			}
			continue
		}
		product := []Complex{coefficients[n]}
		for _, r := range roots {
			next := make([]Complex, len(product)+1)
			for i := range next {
				next[i] = FromInt(0)
			}
			for i, a := range product {
				next[i+1] = c.Add(next[i+1], a)
				next[i] = c.Sub(next[i], c.Mul(a, r))
			}
			product = next
		}
		for i := range coefficients {
			if gap := c.Sub(product[i], coefficients[i]); !gap.HasZero() || gap.upper().log2() > -100 {
				t.Errorf("trial %d: coefficient %d is %v, want %v", trial, i, product[i].approx(), coefficients[i].approx())
			}
		}
	}
}
