package odesolve

import "math"

// The explicit method of Dormand and Prince, of order 5(4) with seven stages, the last of which is the
// first of the next step.

var dopriC = [7]float64{0, 1. / 5, 3. / 10, 4. / 5, 8. / 9, 1, 1}

// dopriA is the tableau. Its last row holds the weights of the method.
var dopriA = [7][6]float64{
	{},
	{1. / 5},
	{3. / 40, 9. / 40},
	{44. / 45, -56. / 15, 32. / 9},
	{19372. / 6561, -25360. / 2187, 64448. / 6561, -212. / 729},
	{9017. / 3168, -355. / 33, 46732. / 5247, 49. / 176, -5103. / 18656},
	{35. / 384, 0, 500. / 1113, 125. / 192, -2187. / 6784, 11. / 84},
}

// dopriE is the difference of the weights from those of the embedded method of order 4.
var dopriE = [7]float64{71. / 57600, 0, -71. / 16695, 71. / 1920, -17253. / 339200, 22. / 525, -1. / 40}

// dopriD are the weights of the last term of the interpolant (Hairer, Nørsett, Wanner, section II.6).
var dopriD = [7]float64{
	-12715105075. / 11282082432, 0, 87487479700. / 32700410799, -10690763975. / 1880347072,
	701980252875. / 199316789632, -1453857185. / 822651844, 69997945. / 29380423,
}

// dopriStride is the number of vectors kept of a step.
const dopriStride = 5

// dopriRecord appends what the interpolant needs of the step dh from y to y1 with the stages k.
func dopriRecord(data, y, y1 []float64, k *[7][]float64, dh float64) []float64 {
	data = append(data, y...)
	for i := range y {
		data = append(data, y1[i]-y[i])
	}
	for i := range y {
		data = append(data, dh*k[0][i]-(y1[i]-y[i]))
	}
	for i := range y {
		change := y1[i] - y[i]
		data = append(data, change-dh*k[6][i]-(dh*k[0][i]-change))
	}
	for i := range y {
		sum := 0.0
		for j := range k {
			sum += dopriD[j] * k[j][i]
		}
		data = append(data, dh*sum)
	}
	return data
}

// dopriInterpolate is the interpolant at the fraction theta of a step. It agrees with the solution and its
// derivative at both ends.
func dopriInterpolate(r []float64, theta float64, y []float64) {
	n, rest := len(y), 1-theta
	for i := range y {
		y[i] = r[i] + theta*(r[n+i]+rest*(r[2*n+i]+theta*(r[3*n+i]+rest*r[4*n+i])))
	}
}

// The test for a stiff problem (Hairer, Wanner, section IV.2): h |lambda|, for the size of the largest
// eigenvalue estimated from the last two stages, is at the border of the region of stability, 3.3, when
// stability limits the step. stiffHits such steps, without calmSteps others in a row between them, are a
// stiff problem.
const (
	stabilityBorder = 3.25
	stiffHits       = 15
	calmSteps       = 6
)

// With a small tolerance the accuracy limits the step of a stiff problem too, below that border: the error
// of the method then grows with lambda. So after firstProbe steps, and again whenever their number has
// tripled, the implicit method is tried from the place reached. A problem for which its step is stiffRatio times as long
// is stiff.
const (
	firstProbe = 100
	stiffRatio = 10
	probeSteps = 12
	// recentSteps are enough to grow from a step cut short at a jump. The steps just after one say nothing.
	recentSteps = 30
)

// implicitStep is the longest step that the implicit method takes among its first ones from (t, y).
func (g *integration) implicitStep(seg segment, t float64, y []float64) float64 {
	if seg.to == t {
		return 0
	}
	seg.from = t
	probe := *g
	probe.segments, probe.most = []segment{seg}, probeSteps
	p := &Path{n: g.N, stiff: true, Start: t, from: t, End: t, Aim: seg.to, y0: y}
	probe.radau(p)
	longest, from := 0.0, t
	for _, end := range p.ends {
		longest, from = math.Max(longest, math.Abs(end-from)), end
	}
	return longest
}

func (g *integration) dopri(p *Path) {
	n := g.N
	work := make([]float64, 11*n)
	take := func() (v []float64) { v, work = work[:n:n], work[n:]; return v }
	var k [7][]float64
	for i := range k {
		k[i] = take()
	}
	y, y1, stage, e := take(), take(), take(), take()
	copy(y, p.y0)
	hits, calm, probeAt := 0, 0, firstProbe
	recent, earlier := 0.0, 0.0 // the longest of the last steps, and of those before
	for _, seg := range g.segments {
		t := seg.from
		g.F(seg.inside(t), y, k[0])
		if !allFinite(k[0]) {
			p.Stop = &Stop{Kind: NotReal}
			return
		}
		h := g.firstStep(seg, y, k[0], 5)
		previous, rejected, noValue := 1e-4, false, false
		for t != seg.to {
			rest := math.Abs(seg.to - t)
			last := h*1.01 >= rest
			if last {
				h = rest
			}
			if !(h >= g.shortest(t)) && !(last && !rejected) {
				p.Stop = &Stop{Kind: Unknown}
				if noValue {
					p.Stop.Kind = NotReal
				}
				return
			}
			if g.enough(p) {
				p.Stop = &Stop{Kind: TooManySteps}
				return
			}
			dh := g.direction * h
			end := t + dh
			if last {
				end = seg.to
			}
			for s := 1; s < 7; s++ {
				for i := range stage {
					sum := 0.0
					for j := 0; j < s; j++ {
						sum += dopriA[s][j] * k[j][i]
					}
					stage[i] = y[i] + dh*sum
				}
				at := t + dopriC[s]*dh
				if s >= 5 {
					at = end
				}
				if s == 6 {
					copy(y1, stage)
				} else if s == 5 {
					copy(e, stage) // the point of the sixth stage, for the test for stiffness
				}
				g.F(seg.inside(at), stage, k[s])
			}
			stiffTop, stiffBottom := 0.0, 0.0
			size := 0.0
			for i := range y {
				a, b := k[6][i]-k[5][i], y1[i]-e[i]
				stiffTop, stiffBottom = stiffTop+a*a, stiffBottom+b*b
				size = math.Max(size, math.Abs(y1[i]))
				e[i] = 0
				for j := range k {
					e[i] += dopriE[j] * k[j][i]
				}
				e[i] *= dh
			}
			finite := allFinite(y1) && allFinite(k[6]) && allFinite(e)
			if !finite {
				h, rejected, noValue = h/4, true, true
				continue
			}
			err := g.norm(e, y, y1)
			// The step after this one, by a controller that also looks at the error of the step before
			// (Hairer, Wanner, section IV.2, with the exponents 0.17 and 0.04).
			shrink := math.Pow(err, 0.17)
			if err > 1 {
				h, rejected, noValue = h/math.Min(5, shrink/0.9), true, false
				continue
			}
			factor := math.Max(0.1, math.Min(5, shrink/math.Pow(previous, 0.04)/0.9))
			previous = math.Max(err, 1e-4)
			if !g.foundStiff && stiffBottom > math.Pow(100*epsilon*size, 2) {
				if h*math.Sqrt(stiffTop/stiffBottom) > stabilityBorder {
					if hits, calm = hits+1, 0; hits >= stiffHits {
						g.foundStiff = true
						return
					}
				} else if calm++; calm >= calmSteps {
					hits = 0
				}
			}
			p.data = dopriRecord(p.step(end, y1), y, y1, &k, dh)
			t = end
			y, y1 = y1, y
			k[0], k[6] = k[6], k[0]
			if p.count%recentSteps == 0 {
				recent, earlier = 0, recent
			}
			recent = math.Max(recent, h)
			if p.count == probeAt {
				probeAt *= 3
				if g.implicitStep(seg, t, y) > stiffRatio*math.Max(recent, earlier) {
					g.foundStiff = true
					return
				}
			}
			grown := h / factor
			if rejected {
				grown = math.Min(grown, h)
			}
			h, rejected, noValue = math.Min(grown, g.longest), false, false
		}
	}
}
