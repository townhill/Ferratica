package polynomial

import (
	"reflect"
	"runtime"
)

// Derivative divides integrates its image h(u) through integrateInnerOutcome, a fresh request, so it
// cannot see that it is already running on an image of itself. RUBI 5.5
// (d+e*x^2)^(3/2)*(a+b*asec(c*x))/x^3 ran asec by parts -> image -> derivative divides -> image ->
// derivative divides -> a field build of a huge unit: 35 minutes solo, 1.5 h in the serial batch,
// before declining (Ferratica-sb2wq). A second substitution u2 = g2(u) inside the image is the
// single substitution g2(g(x)) of the original, which the top-level ddCandidates propose when g2(g(x))
// occurs in the integrand, so the guard loses no reduction; a decline is "not handled", never a
// verdict. The count walks this goroutine's stack (runtime.CallersFrames reports inlined frames too),
// since the inner request carries no link to the outer one.

// routeReentryMaxFrames bounds the stack walk; a deeper stack is only under-counted, which runs the
// route, never skips it.
const routeReentryMaxFrames = 4096

var derivativeDividesFallbackFuncName string

func init() {
	derivativeDividesFallbackFuncName = runtime.FuncForPC(reflect.ValueOf(derivativeDividesFallbackOutcome).Pointer()).Name()
}

// routeFramesOnStack counts the frames of the function named name on this goroutine's stack,
// including the caller's own frame when the caller is that function.
func routeFramesOnStack(name string) int {
	pcs := make([]uintptr, routeReentryMaxFrames)
	n := runtime.Callers(2, pcs)
	frames := runtime.CallersFrames(pcs[:n])
	count := 0
	for {
		frame, more := frames.Next()
		// The circular rotation of a hyperbolic integrand integrates a DIFFERENT, trigonometric function: its
		// request is the outermost request of that function, so the pipeline frames below the rotation do not
		// count (integrate_hyperbolic_circular_rotation.go).
		if name == integrateExprPipelineFuncName && isRotationRouteFrame(frame.Function) {
			return count
		}
		if frame.Function == name {
			count++
		}
		if !more {
			return count
		}
	}
}

// rotationRouteFuncNames are the routes whose inner request integrates a different function of a different
// variable (the circular rotation, the exponential-carrier image, the logarithmic power chart).
var rotationRouteFuncNames []string

func isRotationRouteFrame(name string) bool {
	for _, n := range rotationRouteFuncNames {
		if n == name {
			return true
		}
	}
	return false
}
