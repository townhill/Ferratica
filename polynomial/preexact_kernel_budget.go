package polynomial

// The work cap of the 256-bit comparisons of one refutation for answers with costly special functions: Appell's F1 and
// the functions of package ball (Ferratica-2j83o).

const (
	// preExactKernelWork bounds the work of the kernels in the comparisons, in the units of ballKernelWork (about 0.1 s
	// for 1e8): once it is reached no further sample is started, and the answer is inconclusive. It ends the search only
	// after a sample was DECIDED, so an answer that is wrong at the first sample with a verdict is refuted however much
	// that takes. An answer for 1/((d+e*x)^3*sqrt(a+c*x^4)) has 10 values of F1 and 6 flagged samples, all of them float64
	// conditioning.
	preExactKernelWork = 24 * ballKernelWork
	// preExactAppellWork is what one value of F1 is charged: it takes 0.1 to 0.2 s, and its kernel does not count its work.
	preExactAppellWork = ballKernelWork
	// preExactKernelUndecided is the number of samples without a verdict (a function declined, or nothing but rounding
	// noise) that are examined, in all, before the cap ends a search in which none was decided. The first four samples
	// have |x| > 3, where x^28 is out of the range of F1.
	preExactKernelUndecided = 6
)

// preExactKernelBudget counts the kernel work of one refutation. CLAUDE.md section 7: a work cap, never a clock, so the
// verdict is the same under any load; the correct version compares every flagged sample. An answer that agrees at a
// decided sample and takes the whole of the work is left inconclusive at the others, as every answer with these functions
// was before their kernels. Answers without them are not charged.
type preExactKernelBudget struct {
	work      int64
	undecided int
	decided   bool
}

func (b *preExactKernelBudget) spent() bool {
	return b.work >= preExactKernelWork && (b.decided || b.undecided >= preExactKernelUndecided)
}

// charge adds the kernel work of sample; decided reports whether the sample gave a verdict.
func (b *preExactKernelBudget) charge(sample preExactBigSample, decided bool) {
	work := int64(len(sample.memo.appell))*preExactAppellWork + sample.memo.ballWork
	if work == 0 {
		return
	}
	b.work += work
	if decided {
		b.decided = true
	} else {
		b.undecided++
	}
}
