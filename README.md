# Ferratica – Computer Algebra System and Symbolic Integration Engine

Ferratica is a computer algebra system (CAS) written in Go (Golang), with symbolic integration at its centre. It is built around one question: **does this function have an elementary antiderivative, and if so, what is it?**

For indefinite integrals it implements a large part of the Risch algorithm, though not all of it (see [Known limits](#known-limits)). It follows Manuel Bronstein's *Symbolic Integration I* for exponentials, logarithms and trigonometric functions, and Barry Trager's thesis for the integration of algebraic functions (roots and other algebraic curves).

Around that core sits an interactive shell with more than 1,000 commands for symbolic mathematics beyond integration: differentiation, limits and series, equation solving, Gröbner bases, linear algebra, number theory, numerical analysis and more.

Ferratica runs as a command-line program or an interactive shell (REPL), and can be called from Go as a library. The program and the Go module are both called `ferratica`.

> **Built with AI.** Ferratica was developed using AI coding agents, mainly Anthropic's Claude models, working under human direction. The agents wrote code, tests and documentation to the rules under [Development](#development), which require each algorithm to follow its published source and any deviation from it to be documented. Each antiderivative the program prints has either passed a check (differentiation, exact or numerical, or a proof certificate) or comes with a note saying that it is unverified. Check any answer that matters to you.

`int` is short for `integrate`, so these two commands print the same answer:

```console
$ ./ferratica integrate "x*exp(x)" x
(x - 1)*exp(x)
$ ./ferratica int "x*exp(x)" x
(x - 1)*exp(x)
```

The two integrals below differ only in the last constant. The first has an elementary antiderivative. The second has none, and the program proves it:

```console
$ ./ferratica integrate "x/sqrt(x^4+10*x^2-96*x-71)" x
(1/8)*log(x^8 + 20*x^6 + (-128)*x^5 + 54*x^4 + (-1408)*x^3 + 3124*x^2 + 10001 + (x^6 + 15*x^4 + (-80)*x^3 + 27*x^2 + (-528)*x + 781)*sqrt(x^4 + 10*x^2 + (-96)*x - 71))
$ ./ferratica integrate "x/sqrt(x^4+10*x^2-96*x-72)" x
Non-elementary integral
```

## Contents

- [What it does](#what-it-does)
- [Quick start](#quick-start)
- [Reading the answer](#reading-the-answer)
- [Command line](#command-line)
- [Writing expressions](#writing-expressions)
- [Gallery of integrals](#gallery-of-integrals)
- [The interactive shell](#the-interactive-shell)
- [Using it from Go](#using-it-from-go)
- [How it works](#how-it-works)
- [Repository layout](#repository-layout)
- [Testing](#testing)
- [Benchmarks](#benchmarks)
- [Known limits](#known-limits)
- [Environment variables](#environment-variables)
- [Development](#development)
- [Troubleshooting](#troubleshooting)
- [Mathematical sources](#mathematical-sources)
- [Licence and copyright](#licence-and-copyright)

## What it does

| Area | What you get |
|---|---|
| **Elementary integration** | Antiderivatives of functions built from rational functions, `exp`, `log`, trigonometric, hyperbolic and inverse functions, roots, and algebraic functions given by a polynomial equation |
| **Proofs of non-elementarity** | `Non-elementary integral` is printed only when the engine has proved it |
| **Special functions** | Answers in `Ei`, `li`, `erf`, `Si`, `Ci`, Fresnel integrals, polylogarithms, elliptic integrals, incomplete gamma, hypergeometric and Appell functions when no elementary answer is found |
| **Symbolic parameters** | `1/(a+b*x^2)`, `x^n*log(x)`, `exp(a*x)*cos(b*x)` |
| **Checked answers** | Each antiderivative is differentiated and compared with the integrand, exactly or at sample points, unless its route proves the answer by construction. The program says so when no check passed |
| **Explanations** | `--steps` prints the derivation with theorem and page references; `--trace` prints what the engine did |
| **Output formats** | Plain text, LaTeX, or a typeset PNG image |
| **A general CAS shell** | Limits, series, ODEs, Gröbner bases, matrices, number theory, probability, numerical methods and more |

It is **not** a complete implementation of the Risch algorithm. Some integrals that do have elementary answers come back as `Undecided`. See [Known limits](#known-limits).

## Quick start

To use Ferratica without building it, [download a ready-made program](#download-a-ready-made-program). To build it, you need Git, Go 1.25 or newer, and about 3 GB of free memory for the first build. The only direct Go dependencies are [cobra](https://github.com/spf13/cobra) and [readline](https://github.com/chzyer/readline), and `go build` downloads them. PNG output needs more tools, listed [below](#optional-png-output).

### 1. Install Git and Go

You may have them already. `go version` must report `go1.25` or later:

```bash
git --version
go version
```

**macOS.** Install [Homebrew](https://brew.sh) if you do not have it, then:

```bash
brew install git go
```

**Debian, Ubuntu and similar.** The Go in the distribution's own packages may be older than 1.25, so install the current release from [go.dev](https://go.dev/dl/):

```bash
sudo apt update
sudo apt install -y git curl
GO_VERSION=$(curl -fsSL 'https://go.dev/VERSION?m=text' | head -n 1)
curl -fsSLO "https://go.dev/dl/${GO_VERSION}.linux-amd64.tar.gz"
sudo rm -rf /usr/local/go
sudo tar -C /usr/local -xzf "${GO_VERSION}.linux-amd64.tar.gz"
echo 'export PATH=$PATH:/usr/local/go/bin' >> ~/.profile
export PATH=$PATH:/usr/local/go/bin
go version
```

On a 64-bit ARM machine, write `arm64` in place of `amd64`. The `rm -rf` line removes any earlier Go in `/usr/local/go`, as Go's own [installation instructions](https://go.dev/doc/install) do.

**Windows 10 or 11.** In PowerShell:

```powershell
winget install --id Git.Git -e
winget install --id GoLang.Go -e
```

Then close the window and open a new one, so that `git` and `go` are found. Without `winget`, use the installers from [git-scm.com](https://git-scm.com/downloads/win) and [go.dev](https://go.dev/dl/).

### 2. Get the code

```bash
git clone https://github.com/townhill/Ferratica.git
cd Ferratica
```

You don't need a GitHub account for this. Without Git, choose **Code → Download ZIP** on the repository page and unpack the file.

### 3. Build and run

On macOS and Linux:

```bash
go build
./ferratica integrate "x*exp(x)" x
./ferratica repl
```

On Windows, in PowerShell:

```powershell
go build
.\ferratica.exe integrate "x*exp(x)" x
.\ferratica.exe repl
```

`go build` names the program after the Go module: `ferratica`, or `ferratica.exe` on Windows, in the current folder. On a recent 10-core laptop the first build takes about 15 seconds and up to 3 GB of memory, and produces a program of 50 to 60 MB. Later builds reuse Go's cache and are much faster. `demo` runs a short tour of the engine in about a second.

The examples on the rest of this page use the macOS and Linux form. On Windows, write `.\ferratica.exe` in place of `./ferratica`.

### Download a ready-made program

You don't need Git or Go for this. Choose the download for your computer; each link fetches the file from the newest [release](https://github.com/townhill/Ferratica/releases/latest).

| Your computer | Download |
|---|---|
| Mac, Apple silicon or Intel | [ferratica_macOS_universal.tar.gz](https://github.com/townhill/Ferratica/releases/latest/download/ferratica_macOS_universal.tar.gz) |
| Windows 10 or 11, Intel or AMD processor (most PCs) | [ferratica_windows_amd64.zip](https://github.com/townhill/Ferratica/releases/latest/download/ferratica_windows_amd64.zip) |
| Windows 11 on an ARM processor | [ferratica_windows_arm64.zip](https://github.com/townhill/Ferratica/releases/latest/download/ferratica_windows_arm64.zip) |
| Linux, Intel or AMD processor | [ferratica_linux_amd64.tar.gz](https://github.com/townhill/Ferratica/releases/latest/download/ferratica_linux_amd64.tar.gz) |
| Linux, 64-bit ARM processor | [ferratica_linux_arm64.tar.gz](https://github.com/townhill/Ferratica/releases/latest/download/ferratica_linux_arm64.tar.gz) |

If you're not sure which Windows file you need, open **Settings → System → About**: *System type* says either `x64-based processor` or `ARM-based processor`.

Each download unpacks into a folder of the same name, holding the program, this README and the licence. The commands below assume your browser saved the file in your Downloads folder. If it has already unpacked the file for you, skip the unpacking line.

**On a Mac**, in Terminal:

```bash
cd ~/Downloads
tar -xf ferratica_macOS_universal.tar.gz
cd ferratica_macOS_universal
xattr -d com.apple.quarantine ferratica
./ferratica integrate "x*exp(x)" x
```

The `xattr` line is needed once. Ferratica isn't signed with an Apple developer certificate, so macOS blocks a downloaded copy with a message that it "cannot be opened"; this line tells macOS you trust it. If it answers `No such xattr`, there was nothing to clear and you can carry on.

**On Windows**, in PowerShell (on an ARM PC, write `arm64` in place of `amd64`):

```powershell
cd $HOME\Downloads
Expand-Archive ferratica_windows_amd64.zip -DestinationPath .
cd ferratica_windows_amd64
Unblock-File .\ferratica.exe
.\ferratica.exe integrate "x*exp(x)" x
```

If you'd rather unpack it with File Explorer's **Extract All**, `ferratica.exe` ends up in a `ferratica_windows_amd64` folder inside the one Explorer creates.

`Unblock-File` is needed once. Ferratica isn't signed with a code-signing certificate, so Windows may otherwise warn that the publisher is unknown. If a blue *Windows protected your PC* box appears anyway, choose **More info**, then **Run anyway**.

**On Linux** (on an ARM machine, write `arm64` in place of `amd64`):

```bash
cd ~/Downloads
tar -xf ferratica_linux_amd64.tar.gz
cd ferratica_linux_amd64
./ferratica integrate "x*exp(x)" x
```

From there, use the program as in step 3 above. `ferratica --version` tells you which release you have. If you'd like to check a download, each release's `checksums.txt` lists the SHA-256 of every file: compare it with `shasum -a 256` on a Mac, `sha256sum` on Linux, or `Get-FileHash` in PowerShell.

### Optional: PNG output

`--output png` needs `pdflatex`, ImageMagick and Ghostscript. Text and LaTeX output need none of them.

| System | Install |
|---|---|
| macOS | `brew install --cask basictex`, then `brew install imagemagick ghostscript`, then open a new terminal |
| Debian, Ubuntu | `sudo apt install -y texlive-latex-base imagemagick ghostscript` |
| Windows | `winget install --id MiKTeX.MiKTeX -e` and `winget install --id ImageMagick.ImageMagick -e`, plus Ghostscript from [ghostscript.com](https://ghostscript.com/releases/gsdnld.html) |

On Debian and Ubuntu, if ImageMagick says it is `not authorized` to read the PDF, its security policy blocks PDF files. In `/etc/ImageMagick-*/policy.xml`, change `rights="none"` to `rights="read|write"` on the line with `pattern="PDF"`.

## Reading the answer

Every integral ends in one of three ways:

| Output | Meaning |
|---|---|
| An expression | An antiderivative. The constant of integration is left out |
| `Non-elementary integral` | **Proved:** no elementary antiderivative exists. No special-function answer was found either |
| `Undecided: no elementary antiderivative found` | **Not a proof.** The engine found no answer and no proof. An elementary antiderivative may still exist |

An answer can be followed by a note:

| Note | Meaning |
|---|---|
| *(none)* | A check of the answer passed |
| `Note: unverified: the verifier skipped this answer or could not certify it.` | The check did not finish or was inconclusive |
| `Note: unverified (pending review): no check of this answer passed.` | Nothing confirmed this answer. Check it before relying on it |

For example:

```console
$ ./ferratica integrate "log(log(x))/(x+1)" x
Undecided: no elementary antiderivative found
$ ./ferratica integrate "1/(x*(a+b*x^4)^(1/4))" x
(1/4)*(Σ_{z: a*z^4 - 1 = 0} z*log(z*(b*(x^4) + a)^(1/4) - 1))
Note: unverified (pending review): no check of this answer passed.
```

Some points to keep in mind:

- **A special-function answer does not say whether an elementary one exists.** `∫ exp(x)/x dx = Ei(x)` is a correct antiderivative, and here the engine can also prove there is no elementary one (`--steps` shows that verdict). In general the two questions are separate.
- **Two correct answers can look different.** They may differ by a constant, or by a constant on each interval between singularities.
- **`log` has no absolute value.** Answers are over the complex numbers, so `∫ 1/x dx` is `log(x)`, not `log|x|`.
- **The exit status reports errors only.** All three outcomes exit with status 0. Input that cannot be read or converted exits with status 1. A script that needs the verdict should read the text or use the [Go API](#using-it-from-go).

## Command line

```text
ferratica integrate [expression] [variable] [flags]
ferratica defint [expression] [variable] [a] [b] [flags]
ferratica multint [expression] [x] [a] [b] [y] [c] [d]... [flags]
ferratica diff [expression] [x] [y]...
ferratica gradient|hessian [expression] --vars x,y
ferratica jacobian "[f, g]" --vars x,y
ferratica critical [expression] --vars x,y [--interval a,b]
ferratica minimize|maximize [expression] --vars x,y [--where "x+y <= 1"]... [--assume "a > 0"] [--numeric | --start x=2,y=1] [--time-limit 20s]
ferratica nsolve ["lhs = rhs"] [x] [--start x0 | --interval a,b]
ferratica nsolve ["lhs = rhs"]... --vars x,y --start "x=1,y=2"
ferratica nintegrate [expression] [x] [a] [b] [y] [c] [d]... [--time-limit 20s]
ferratica evalf [expression] [--digits N] [--eval-points FILE]
ferratica fit [model] --vars x --parameters a,k --data points.json [--start a=2,k=1]
ferratica ndsolve ["equation"]... [y] [t] [a] [b] --ic "y(0) = 1"
ferratica inverse|rref|nullspace|charpoly|eigenvectors|orthogonalize|qr|jordan --matrix "[[..],[..]]"
ferratica linsolve --matrix "[[..],[..]]" --rhs "[..]"
ferratica solve [equation]... --vars x,y
ferratica repl
ferratica demo
ferratica completion [bash|zsh|fish|powershell]
ferratica help [command]
```

### `integrate`

The variable defaults to `x`, and `int` is short for `integrate`. These four commands do the same thing:

```bash
./ferratica integrate "x*exp(x)"
```

```bash
./ferratica integrate "x*exp(x)" x
```

```bash
./ferratica int "x*exp(x)" x
```

```bash
./ferratica integrate "int(x*exp(x), x)"
```

Always put the expression in quotes, because `*`, `(` and `^` mean something to the shell.

The output is the antiderivative alone, on one line, so another command can read it back. A note follows on the next line when the answer is unverified (see [Reading the answer](#reading-the-answer)). `--output latex` prints the whole equation, and `--output json` prints one JSON object.

| Flag | Values | Effect |
|---|---|---|
| `--output` | `text` (default), `latex`, `png` | Output format |
| `--steps` | | Show the derivation: the theorems used, the differential field, each reduction and the verdict |
| `--trace` | *(no value)*, `debug` | Show what the engine did, phase by phase. `--trace=debug` adds progress lines and stages that changed nothing |
| `--algebraic-log-display` | `explicit` (default), `canonical`, `both` | How to write a sum of logarithms over the roots of a polynomial |

### LaTeX and PNG

```console
$ ./ferratica integrate "1/x" x --output latex
$\int \frac{1}{x}\,dx = \log\left(x\right)$
```

`--output png` typesets the result and writes `integral_<expression>_d<variable>_<hash>.png` to the current directory, or to the directory named in `BL_OUTPUT_IMAGE_DIR`. It needs `pdflatex` and ImageMagick.

### Sums over roots

When an answer needs the roots of a polynomial that has no simple roots, the logarithms are written as a sum over those roots. `canonical` always uses this form. `explicit` writes the roots out when it can, which for a cubic means long nested radicals.

```console
$ ./ferratica integrate "1/(x^3+2*x+1)" x --algebraic-log-display canonical
Σ_{z: -59*z^3 + 6*z + 1 = 0} z*log((4*z + 1)*x + 3*z)
$ ./ferratica integrate "1/(x^5-x-1)" x
Σ_{z: -2869*z^5 - 160*z^3 + 80*z^2 - 15*z + 1 = 0} z*log((-4*z + 1)*x - 5*z)
```

Read the first as: for each root `z` of `-59z³ + 6z + 1 = 0`, take `z·log((4z+1)x + 3z)`, and add the results.

### Showing the derivation

`--steps` follows the book's algorithms and cites the theorem and page behind each decision. The output has these parts:

| Part | Content |
|---|---|
| `PROBLEM` | The question |
| `FRAME` | Liouville's theorem: the form any elementary answer must take |
| `TOWER` | The differential field the integrand lives in, one generator at a time |
| `REDUCTION` | Each algorithm that ran, with its inputs, hypotheses and outputs |
| `BOXES` | The book's algorithms, restated for reference |
| `ASSEMBLE`, `VERIFY`, `TRANSLATE` | For an elementary result: the pieces put together, checked, and written in `x` |
| `RECONCILE` | How the derivation compares with the printed answer |
| `VERDICT` | The result, such as elementary or proved not elementary |

The printed answer often comes from a faster route than the textbook algorithm. `RECONCILE` names that route and says whether the two agree.

An extract, with `[...]` where lines are left out:

```console
$ ./ferratica integrate "x*exp(x)" x --steps
[...]
PROBLEM    ∫ x*exp(x) dx. Decide whether it is elementary and, if so, find it.
[...]
TOWER      K₀ = ℚ(x), D = d/dx.
           t1 = exp(x): hyperexponential monomial, D(t1) = t1
[...]
           [exp] IntegrateHyperexponential (Bronstein p.163)
[...]
             Output ∫f dx = (x - 1)*t1
[...]
```

### `defint`

`defint` computes a definite integral. The bounds are expressions: numbers, constants such as `pi/2`, a symbol, or `oo` and `-oo`.

```console
$ ./ferratica defint "sqrt(1+4*x^2)" x 0 1
(1/4)*log(sqrt(5) + 2) + (1/2)*sqrt(5)
```

A bound that starts with a minus sign goes after `--`, and flags may come before it:

```console
$ ./ferratica defint "abs(x)" x --output json -- -1 2
{"command":"defint","value":{"re":"2.500000000000000000000000e+00","im":"0.0"},"input":["abs(x)","x","-1","2"],"status":"ok","result":"5/2","antiderivative":"(1/2)*x*abs(x)","method":"ftc","elapsed_seconds":0.003,"version":"v0.1.5"}
```

An improper integral is the limit of the antiderivative at the bound or the singular point. It is divergent when that limit is infinite or does not exist; the result is then `oo`, `-oo`, or `undefined` when it tends to neither. A singularity inside the interval makes the integral divergent: a principal value is never given.

```console
$ ./ferratica defint "x*exp(-x^2)" x 0 oo
1/2
$ ./ferratica defint "log(x)" x 0 1
-1
$ ./ferratica defint "1/x^2" x -- -1 1
oo
Note: the integral diverges.
$ ./ferratica defint "1/x" x -- -1 1
undefined
Note: the integral diverges, and not to oo or -oo.
```

A symbol other than the variable stands for a real number. A value that needs a condition on the symbols comes with it:

```console
$ ./ferratica defint "1/(x+y)" y 1 2
log(x + 2) - log(x + 1)
Note: this holds for x > -1.
```

The conditions are sufficient: outside them the integral may have the same value, another one or none. Where the sign of a symbol matters, one answer is given: a real value before one with `i`, and usually the one for positive symbols.

A value is printed only when it is established. Otherwise the integral is declined, with the reason, and the exit status is still 0:

```console
$ ./ferratica defint "x^x" x 0 1
unsupported: definite integration unsupported for this integrand: no antiderivative was found
```

Declining says nothing about the integral: it may converge or diverge. `--output json` prints one object with these fields:

| Field | Meaning |
|---|---|
| `input` | The four arguments |
| `status` | `ok`, also for a divergent integral; `unsupported` when the integral is declined; `error` when an argument cannot be read (exit status 1) |
| `result` | The exact value, in the input syntax; `oo`, `-oo` or `undefined` for a divergent integral. Empty unless the status is `ok` |
| `conditions` | The relations between the symbols under which the value holds, such as `["x > -1"]`. Absent when none is needed |
| `convergence` | `convergent` or `divergent` for an improper integral: a bound is infinite, or the integrand is not bounded. Absent for a proper one |
| `value` | The numeric value, `{"re": "...", "im": "..."}` with 25 significant digits, as `evalf` prints it. Absent when the result has a free symbol or a function `evalf` cannot evaluate, and for a divergent integral |
| `antiderivative` | The antiderivative the value was computed from. Absent for the method `curated_family`, and when the pieces of the interval have different ones |
| `method` | How the value was established (below) |
| `error` | The reason, for `unsupported` and `error` |
| `elapsed_seconds`, `version` | As for `integrate` |

| `method` | Meaning |
|---|---|
| `curated_family` | The integrand and bounds matched a definite-integral family of the exact library |
| `ftc` | `F(b) - F(a)`, after structural rules found no possible singularity of the integrand and no possible discontinuity of the antiderivative `F` on the interval. The value was also compared with a numerical quadrature of the integrand, which can only reject it |
| `ftc_jump_corrected` | `F` may jump inside the interval. Every jump was located and subtracted with one-sided limits, and the value agreed with a numerical quadrature |
| `ftc_entire` | `F(b) - F(a)` with symbolic parameters, for an integrand and antiderivative that are entire in the variable (polynomials, `exp`, `sin`, `cos`, `sinh`, `cosh`). The formula then holds for every value of the bounds |
| `ftc_limits` | The integrals the other methods decline. The interval is cut where the integrand or `F` is not continuous, and each piece is the difference of the one-sided limits of `F` at its ends. Numerical checks of the derivative of `F` and of the value can only reject it |
| `terms` | The sum of the integrals of the terms of the integrand, each by one of these methods, for a sum with functions of unrelated arguments such as `sin(sqrt(x)) - sin(x^2)` |
| `impulses` | The integrand has impulses, `dirac(x - p)`. Each one between the bounds adds the value of its factor at `p`; one at a bound is declined |

For `ftc_limits` the points where the integrand or `F` may not be continuous are the zeros of the quantities they divide by, of the arguments of `log`, of the radicands, of the cosine for `tan` and `sec`, of the sine for `cot` and `csc`, of `1 - u` and `1 + u` for `arcsin`, `arccos` and `arctanh` of `u`, and of the arguments of `abs`, `sign`, `Ei`, `Ci`, `Chi`, `coth` and `csch`. With a symbol, a condition is stated under which there is no such zero between the bounds.

These are declined:

- an integrand without an antiderivative the engine finds, for example `x^x`;
- an interval on which those zeros cannot all be located, for example `(1+exp(x))/(x+exp(x))` on `[-1, 3]` or `tan(a*x)` on `[0, 1]`, or infinitely many of them, for example `tan(x)` on `[0, oo)`;
- a function whose continuity or limit at infinity the engine does not know, for example `x/(exp(x)-1)` on `[0, oo)`, whose antiderivative has a dilogarithm there;
- a value that a numerical check rejects.

`--time-limit` stops a computation that has not finished (20s unless given; 0 means no limit). The integral is then `unsupported`.

### `multint`

`multint` computes an iterated integral. Each variable is followed by its two bounds, the innermost integral first, and a bound may use the variables that come later:

```console
$ ./ferratica multint "3*x^2+y^3" x "y^2" "2*y" y 0 2
1664/105
$ ./ferratica multint "rho^2*sin(phi)" rho 0 "sin(phi)" phi 0 pi theta 0 "2*pi"
(1/4)*pi^2
```

Each integral is computed as by `defint`, on the result of the one before it. The variables of the outer integrals lie between their bounds, so `y > 0` is met when `y` runs from 0 to 2, and is not stated as a condition. When one of the integrals diverges, so does the whole.

```console
$ ./ferratica multint "x*y" x 0 y y 0 a --output json
{"steps":[{"variable":"x","result":"(1/2)*y^3","result_latex":"\\frac{1}{2} \\cdot y^{3}"},{"variable":"y","result":"(1/8)*a^4","result_latex":"\\frac{1}{8} \\cdot a^{4}"}],"command":"multint","input":["x*y","x","0","y","y","0","a"],"status":"ok","result":"(1/8)*a^4","result_latex":"\\frac{1}{8} \\cdot a^{4}","elapsed_seconds":0.006,"version":"..."}
```

The fields are those of `defint`, without `antiderivative` and `method`, and `steps`: one entry per variable, in order, with `variable`, `result` (the value of the integral up to this variable) and `result_latex`. When an integral is declined the status is `unsupported` and `error` names its variable: `integrating over x: ...`. `--time-limit` is the limit of all the integrals together.

`call "iterated_integral(f, x, a, b, y, c, d)"`, `double_integral`, `triple_integral` and `volume_integral` give the same answers. There `value` is the exact result, as for every `call`, and the number is in `numeric_value`.

### Partial derivatives: `diff`, `gradient`, `hessian`, `jacobian`

`diff` takes one variable or several, which are differentiated in turn; `x^2` is short for `x x`:

```console
$ ./ferratica diff "x^2*y" x y
2*x
$ ./ferratica diff "exp(x*y)*sin(y)" x^2 y
x*y^2*exp(x*y)*sin(y) + 2*y*exp(x*y)*sin(y) + y^2*exp(x*y)*cos(y)
```

After every step like terms are collected and common factors cancelled. The result does not depend on the order in which the variables are given.

**Undefined functions.** A function the program does not have, such as `f(x)` or `f(x,y)`, is one without a definition, and the product and chain rules apply to it. The derivative is written in Mathematica's notation, which every command reads back:

| Text | LaTeX | Meaning |
|---|---|---|
| `Derivative(1)(f)(x)` | `f'\left(x\right)` | f′(x); with 2 and 3, `f''` and `f'''` |
| `Derivative(4)(f)(x)` | `f^{(4)}\left(x\right)` | the fourth derivative |
| `Derivative(1, 0)(f)(x, y)` | `f^{(1,0)}\left(x, y\right)` | f differentiated once in its first argument, taken at (x, y) |

```console
$ ./ferratica diff "f(x)*g(x)" x
Derivative(1)(f)(x)*g(x) + f(x)*Derivative(1)(g)(x)
$ ./ferratica diff "f(x,y(x))" x
Derivative(1, 0)(f)(x, y(x)) + Derivative(0, 1)(f)(x, y(x))*Derivative(1)(y)(x)
$ ./ferratica diff "x^2 + y(x)^2" x
2*x + 2*y(x)*Derivative(1)(y)(x)
```

The last one is implicit differentiation. A name that is a symbol and a function in the same input is declined, so `x(x+1)` is not taken for a product.

**Lists.** A list or matrix is differentiated entry by entry: `diff "[x^2, x]" x` is `[2*x, 1]`. For a matrix, JSON also has `matrix` and `matrix_latex`.

`gradient`, `hessian` and `jacobian` take the variables in `--vars`:

```console
$ ./ferratica gradient "x^2*y" --vars x,y
[2*x*y, x^2]
$ ./ferratica hessian "x^2*y" --vars x,y
[[2*y, 2*x], [2*x, 0]]
$ ./ferratica jacobian "[x*y, x^2+y]" --vars x,y
[[y, x], [2*x, 1]]
$ ./ferratica gradient "x^2*y" --vars x,y --direction "[3,4]"
(6/5)*x*y + (4/5)*x^2
```

In JSON, `matrix` holds the entries as rows of strings and `result_latex` is a `bmatrix`. The gradient is a matrix of one row, the Jacobian matrix of the function. With `--direction`, `result` is the directional derivative, the gradient times the unit vector along the list, and `matrix` is still the gradient. Symbols in the direction are taken to be real, and `conditions` says when it is not zero.

Without `--vars` the three names are the commands of the shell, as before: `gradient "x*y" "[x,y]"` gives `arguments` and `value`, and no LaTeX.

A derivative of more than 200 steps, or with more than 4000 terms, is `unsupported`, and so is a function of the program that has no derivative rule, such as `floor`.

### Critical points: `critical`

`critical` solves gradient = 0 with the code of `solve --vars` and classifies each real point by the Hessian matrix. An expression that starts with a minus sign goes after `--`:

```console
$ ./ferratica critical --vars x,y -- "-2*x^2+x^4+3*y-y^3"
x = -1, y = -1: local minimum, value -3
x = -1, y = 1: saddle, value 1
x = 0, y = -1: saddle, value -2
x = 0, y = 1: local maximum, value 2
x = 1, y = -1: local minimum, value -3
x = 1, y = 1: saddle, value 1
$ ./ferratica critical "x^2+x^2*y^2+y^4" --vars x,y --output json
{"command":"critical","input":"x^2+x^2*y^2+y^4","status":"ok","result":"[[0, 0]]","result_latex":"\\left[\\left[0, 0\\right]\\right]","points":[{"point":{"x":"0","y":"0"},"point_latex":{"x":"0","y":"0"},"value":"0","value_latex":"0","classification":"undecided","determinant":"0","determinant_latex":"0"}],"variables":["x","y"],"elapsed_seconds":0.001,"version":"..."}
```

| Field of a point | Meaning |
|---|---|
| `point`, `point_latex` | The variables with their values |
| `value`, `value_latex` | The value of the function there |
| `classification` | `local_minimum` when every eigenvalue of the Hessian matrix is positive, `local_maximum` when every one is negative, `saddle` when there are both, and `undecided` otherwise |
| `determinant`, `determinant_latex` | The determinant of the Hessian matrix. Absent where a second derivative has no value |

`undecided` means that it is not known here what the point is: the Hessian test fails, or the signs depend on another symbol, as for `a*x^2+y^2`. Other symbols are taken to be real, and `conditions` lists what the points need of them. `points` is `[]` when there is no critical point. Points that are not real, or where the function has no real value, are left out. The function is taken as given: `x^2+y^2+x/x` has no value at the origin, and so no critical point there.

The list is complete or there is none. The status is `unsupported` when

- the function is not real around a point, as for `sqrt(-1)*x^3+x^2+y^2`, or is so only for some values of another symbol, as for `x^2+y^2+log(a)`;
- the critical points are not isolated, as for `(x^2+y^2-1)^2`, or infinitely many, as for `sin(x)`;
- `solve --vars` declines the equations, or it is not decided whether a solution is real;
- the gradient may have no value at a point where the function has one, as for `sqrt(x^2+y^2)` at the origin: such a point is not found by solving gradient = 0.

With `--interval a,b`, a function of one variable is searched from a to b, both included. `method` is then `symbolic` for the points of the list above, or `interval arithmetic` where that is declined. In the second case the points are decimal numbers without LaTeX fields, `determinant` is the second derivative, and `residual` the size of the first. Interval arithmetic proves that no point is missing. `excluded` lists the points where the function has a value and no derivative. A point where the first and the second derivative are both 0 is declined, unless the symbolic way finds it.

```console
$ ./ferratica critical "exp(-2*(x-2)^2)+exp(-(x-4)^2)" --vars x --interval 0,6
x = 2.019624476951338: local maximum, value 1.0190337420646298
x = 2.9216726119855023: local minimum, value 0.49548625334443896
x = 3.998644440520845: local maximum, value 1.000337281555304
```

### Largest and smallest values: `minimize` and `maximize`

`minimize` and `maximize` find the smallest and the largest value of a function, on its whole domain or where the conditions of `--where` hold, and the places where it has it:

```console
$ ./ferratica maximize "x/(x^2+1)" --vars x
1/2 at x = 1
$ ./ferratica minimize "x^4-x^2" --vars x --where "-1/2 <= x" --where "x <= 2"
-1/4 at x = sqrt(2)/2
$ ./ferratica maximize "4*x-3*y+2*z" --vars x,y,z --where "3*x-5*y+z <= 60" --where "x-y+2*z <= 10" --where "x+y-z <= 20" --where "x >= 0 and y >= 0 and z >= 0"
45 at x = 15, y = 5, z = 0
$ ./ferratica maximize "x*y" --vars x,y --where "x^2+y^2 = 1"
1/2
at x = -sqrt(2)/2, y = -sqrt(2)/2
at x = sqrt(2)/2, y = sqrt(2)/2
$ ./ferratica maximize "1/(x-2)" --vars x
oo, not attained: approached for x -> 2
$ ./ferratica maximize "x/(x^2+1)" --vars x --output json
{"command":"maximize","value":"1/2","numeric_value":0.5,"input":"x/(x^2+1)","status":"ok","result":"1/2","result_latex":"\\frac{1}{2}","points":[{"point":{"x":"1"},"point_latex":{"x":"1"},"on_boundary":false}],"variables":["x"],"method":"critical points and limits","where":[],"attained":true,"value_latex":"\\frac{1}{2}","all_points":true,"global":true,"elapsed_seconds":0.003,"version":"..."}
```

| Flag | Effect |
|---|---|
| `--vars x,y` | The variables. Needed |
| `--where` | A condition with `<`, `<=`, `>`, `>=` or `=`, also in a chain (`0 <= x <= 6`) or joined by `and`. May be repeated |
| `--assume` | What is known of the other symbols: `maximize "x*(p-x)" --vars x --assume "p > 0"` gives `(1/4)*p^2` |
| `--numeric` | Search numerically at once. Otherwise that is done only when the exact methods decline |
| `--start x=2,y=1` | Search numerically for a local extreme near this point |
| `--time-limit 20s` | The time for the whole search; `0` is no limit |

| Field | Meaning |
|---|---|
| `value`, `value_latex` | The largest (smallest) value, or the least upper (greatest lower) bound when `attained` is false: an expression, `oo` or `-oo`, or a decimal number of the numeric search |
| `numeric_value` | `value` as a number. Absent when it is infinite or holds a symbol |
| `attained` | Whether the function has the value somewhere |
| `points` | The places: each has `point`, `point_latex`, `on_boundary` (a condition is tight there, or the function ends there), for a periodic function `periodic` and `periodic_latex`, its period, and in a numeric answer `residual`, the largest amount by which a condition, or the condition for an extreme, fails there. `[]` when `attained` is false |
| `all_points` | `false` when there may be more places than those in `points` |
| `approached`, `approached_latex` | A place where a value that is not attained is approached: `{"x": "oo"}` or `{"x": "2"}` |
| `feasible` | `false` when no point satisfies the conditions. Then there is no `value`. Absent otherwise |
| `global` | `true` only when it is proved that no value is beyond this one, for a numeric answer up to a relative error of about 1e-10 |
| `bound` | In a numeric answer, a number that is proved to be beyond every value |
| `time_limit_reached` | `true` when `--time-limit` ended the numeric search |
| `where` | The conditions as they were read |
| `method` | How the answer was found; see below |

The exact methods come first:

- `critical points and limits`, for one variable: the values at the critical points, at the ends and where the derivative does not exist, and the limits at infinity and at poles.
- `simplex`, for a linear function under linear conditions, in rational numbers.
- `critical points and Lagrange multipliers`, for several variables. The best of these points is the answer only where it is proved that there is a best value: on a closed and bounded set, or when the function grows at infinity.

When they decline, a numeric search follows:

- `branch and bound with interval arithmetic`: every part of the set was searched or excluded, so `global` is `true`.
- `local searches from many starting points`: the best value found, with `global` `false`.
- `local search`, with `--start`: a local extreme near the point, with `global` `false`.

```console
$ ./ferratica maximize "exp(-2*(x-2)^2)+exp(-(x-4)^2)" --vars x --where "0 <= x <= 6"
1.0190337420646298 at x = 2.019624476951338
$ ./ferratica maximize "exp(-2*(x-2)^2)+exp(-(x-4)^2)" --vars x --start x=4
1.000337281555304 at x = 3.998644440520845
not proved to be the best value of all
```

The status is `unsupported`, with the reason, when the answer depends on the sign of a symbol that `--assume` does not settle, and when neither way decides: for a numeric search that is mostly a value that is approached at infinity, as in `minimize "(x*y-1)^2+x^2"`.

### Numeric answers: `nsolve` and `nintegrate`

When there is no exact answer, these two commands give a numeric one. Both print text by default and one JSON object with `--output json`. A number is printed only when the method established it; otherwise the status is `unsupported` and the reason is given.

`nsolve` finds roots of an equation in one unknown, and with `--vars` one solution of a [system](#one-solution-of-a-system-nsolve---vars). The equations may contain no other symbol.

```console
$ ./ferratica nsolve "x^5-x-1" x --start 1
[1.1673039782614187]
$ ./ferratica nsolve "cos(x) = x" x --interval 0,1
[0.7390851332151607]
$ ./ferratica nsolve "x^5-x-1" x
[1.1673039782614187, -0.7648844336005848 - 0.35247154603172626*i, -0.7648844336005848 + 0.35247154603172626*i, 0.18123244446987538 - 1.0839541013177107*i, 0.18123244446987538 + 1.0839541013177107*i]
$ ./ferratica nsolve "x^2+1 = 0" x --start 1
unsupported: Newton's iteration from 1 stopped at x = 0, where |f| = 1 and the function does not change sign; the derivative vanishes there: no real root was established from this starting value
```

| Form | Method | What is established |
| --- | --- | --- |
| `--start x0` | `newton`: Newton's iteration, each step halved until \|f\| decreases | The point it stops at is printed only if f is zero there, or f changes sign next to it (the sign change is then bisected), or f touches zero without changing sign (a root of even multiplicity). |
| `--interval a,b` | `bisection`, down to two neighbouring float64 numbers | f has opposite signs at a and b, and the sign change is checked not to be a pole or a jump. For a continuous f this locates a root to the last digit of float64. |
| neither | `polynomial-roots`: every root, real and complex, of a polynomial of degree at most 18 with numeric coefficients | As many roots as the degree, pairwise separated, each with a residual below 2^-190 of the size of the polynomial's terms at 256 bits. These are numerical checks, not a proved enclosure of each root. A repeated root is declined. |

The JSON object has `solutions` (the roots as strings), `roots` (each root as `{"re", "im"}`), `method`, `iterations`, `residual` (the largest \|f\| at the numbers printed, as measured) and `converged`, which is true for every result printed.

#### One solution of a system: `nsolve --vars`

With `--vars`, every argument is an equation, there are as many equations as unknowns, and `--start` gives each unknown a starting value.

```console
$ ./ferratica nsolve "x^2+4*x*y+y^2 = 4" "5*x^2-4*x*y+2*y^2 = 8" --vars x,y --start "x=-1,y=-0.25"
x = -1.3926212476455828, y = -0.3481553119113957
$ ./ferratica nsolve "exp(x) = y" "x + y = 1" --vars x,y --start "x=1,y=1"
x = 0, y = 1
$ ./ferratica nsolve "x^2+y^2 = -1" "x = y" --vars x,y --start "x=1,y=2"
unsupported: Newton's method from x = 1, y = 2 stopped at x = 5.294238475254686e-09, y = 5.294238475254686e-09, where the largest residual is 1: no real solution was established from this starting point
```

This is **one** solution, the one Newton's method reaches from the starting point. Other solutions may exist, real or complex, and the result says nothing about them.

The point is printed only when every equation is exactly zero there, or when the next Newton correction is below 1e-12 of the size of the point and one Newton step from each neighbouring point leads back to it. Otherwise the status is `unsupported`: no convergence in 200 iterations, a point outside the domain, a singular matrix of partial derivatives (also at a multiple solution), or a number of equations that differs from the number of unknowns.

A starting value is an expression with a real value, such as `pi/2` or `1e-9`.

In JSON, `solutions` is a list with one object, `[{"x": "0", "y": "1"}]`, as for `solve --vars`, and `variables` repeats the unknowns. `residual` is the largest \|lhs − rhs\| at the numbers printed. `method` is `newton`, or `newton-finite-difference` when an equation has no symbolic partial derivative. `iterations` and `converged` are as for one equation, and there is no `roots`.

#### `nintegrate`

`nintegrate`, or `nint` for short, integrates in one or several variables. The bounds are expressions with a real value, or `oo` and `-oo`, and a negative bound goes after `--`.

```console
$ ./ferratica nintegrate "exp(-x^2)*cos(x^3)" x 0 "pi^(1/3)"
0.701565695632942
$ ./ferratica nint "sin(x)/x" x 0 1
0.946083070367183
$ ./ferratica nintegrate "exp(x)" x -- -1 1
2.3504023872876
$ ./ferratica nintegrate "1/x" x -- -1 1
unsupported: the integrand has no real value at x = 0, between the bounds: division by zero
$ ./ferratica nintegrate "exp(-x^2)" x -- -oo oo
1.7724538509055
$ ./ferratica nintegrate "exp(sin(x*y))" x 0 pi y 0 pi
15.50915577
$ ./ferratica nintegrate "3*x^2+y^3" y 0 x x 0 1
0.8
```

With several variables the innermost comes first, as for [`multint`](#multint), and a bound may use the variables after its own.

The method is adaptive Gauss-Kronrod quadrature (the 7-point and 15-point rules). The JSON object has `value`, `method`, `error_estimate` and `evaluations`. The error estimate is the sum over the panels of the difference between the two rules. It is an estimate, not a bound, and the value is printed with only the digits it supports. A pole inside the interval or at a bound and a complex-valued integrand are declined.

For several variables and for infinite bounds, each integral is first carried to a finite interval by a change of variable, and the rules have 10 and 21 points. The fields are the same:

| | One variable, finite bounds | One variable, an infinite bound | Two variables | Three or more |
| --- | --- | --- | --- | --- |
| `method` | `adaptive-gauss-kronrod-7-15` | `transformed-adaptive-gauss-kronrod-10-21` | `iterated-adaptive-gauss-kronrod-10-21` | `iterated-adaptive-gauss-kronrod-10-21` |
| Tolerance, relative to the integral of \|f\| | 1e-12 | 1e-12 | 1e-10 | 1e-8 |
| Most `evaluations` | 200000 | 200000 | 100000000 | 100000000 |
| Time limit (`--time-limit`) | none unless given | 20s | 20s | 20s |

`error_estimate` includes the estimated errors of the inner integrals. An integral that diverges, that converges only by cancellation (`sin(x)/x` from 0 to `oo`), or whose estimate does not reach the tolerance within these limits is `unsupported`, with the reason.

Both commands evaluate the function in 256-bit arithmetic, with special functions included and the principal branches of `evalf`, and round each value to float64. For several variables and infinite bounds `nintegrate` uses float64 where a bound on the rounding error shows that it is as good. The iteration and the quadrature sums are float64, so no result carries more than the 17 digits of a float64. `ferratica nsolve --help` and `ferratica nintegrate --help` give the exact acceptance rules.

### `evalf`

`evalf` gives the value of an expression to as many digits as you ask for, up to 10000, and says how many of them are certain:

```console
$ ./ferratica evalf "exp(pi*sqrt(163))" --digits 40
{"command":"evalf","input":"exp(pi*sqrt(163))","status":"ok","result":"2.625374126407687439999999999992500725972*10^(17)","values":[{"re":"2.625374126407687439999999999992500725972e+17","im":"0.0","digits":40}],"elapsed_seconds":0.001,"version":"..."}
```

Without `--digits` it prints 25. A list or a matrix gives the value of each entry. An expression with symbols needs `--eval-points`, a JSON file such as `[{"x": "1/3"}, {"x": "pi"}]`; a coordinate in quotes is the exact number that it writes. Section 6.9 of the [manual](manual.md#69-values-to-any-number-of-digits-evalf) describes the output and the functions.

### Curve fitting: `fit`

`fit` finds the parameters of a model for which the sum of the squares of (value − model) over given points is smallest.

```console
$ cat points.json
[[0,3.02],[0.5,2.09],[1,1.52],[1.5,1.04],[2,0.74],[2.5,0.53],[3,0.37],[3.5,0.25]]
$ ./ferratica fit "a*exp(-k*x)" --vars x --parameters a,k --data points.json
3.01019756621175*exp(-0.70155948251973*x)
a = 3.0101975662117466 (standard error 0.0161)
k = 0.7015594825197341 (standard error 0.0066)
$ ./ferratica fit "a*x+b*x" --vars x --parameters a,b --data points.json
unsupported: the points do not determine a and b: they can be changed together without a change of the model at any point
```

| Flag | Value |
| --- | --- |
| `--vars x,y` | The variables, in the order of the numbers of a point. |
| `--parameters a,k` | The parameters to find, in any order. A symbol of the model that is in neither list is an `error`. |
| `--data FILE` | A JSON list of points, each a list of numbers: the values of `--vars`, then the value to fit. |
| `--weights FILE` | A JSON list with one number from 0 on for each point, which multiplies its square. A point of weight 0 is left out. |
| `--start a=2,k=1` | Starting values, for all parameters or for some. Without the flag they are looked for. A linear model needs none. |
| `--exact` | Solve a linear model in rational numbers, and answer with fractions. The numbers of the files are taken as the decimals they are written as. |
| `--time-limit 20s` | Stop after this time with status `unsupported`. `0` is no limit. |

*   **Linear models.** A model is linear when no derivative by a parameter contains a parameter, as in `a + b*x + c*sin(x)`. It is solved by orthogonalization with iterative refinement, without the normal equations, whose rounding errors are far larger. Where rounding hides what the points determine, it is solved in rational numbers instead.
*   **Other models.** The Levenberg-Marquardt method, with the symbolic derivatives. A result is a point where the sum is smallest near by: the gradient is 0 to within the rounding errors, and the matrix of second derivatives is positive definite. It is not proved to be the smallest of all.
*   **Starting values.** Without `--start`, parameters that enter linearly are solved for, and the others take trial values of the size that the spacing and the range of the points give them. Frequencies are tried up to half a period between neighbouring points. `start` in the JSON object says which values led to the result. `alternatives` lists clearly different parameters that fit equally well, or better than those reached from `--start`.
*   **Digits.** `result` has the digits that the rounding of float64 leaves certain. This says nothing about the noise in the points; the standard errors do.
*   **Standard errors.** They are the square roots of the diagonal of `covariance`, which is the inverse of JᵀWJ times `sum_of_squares`/`degrees_of_freedom`, J being the derivatives of the model and W the weights. Weights are therefore relative ones. For a model that is not linear this is the usual first-order estimate.

**Declined** with status `unsupported` and the reason: points that do not determine the parameters (the reason names them), a search that does not settle, a model without a finite real value at some point, and with `--exact` a model that is not linear or has a value that is not rational.

| Field | Value |
| --- | --- |
| `result` | The model with the parameters put in. |
| `parameters` | For each parameter, in the order of `--parameters`, `name`, `value`, `standard_error` and, with `--exact`, the fraction as `exact`. |
| `sum_of_squares` | The weighted sum of the squares. With `--exact` also `sum_of_squares_exact`, a fraction. |
| `r_squared` | 1 less that sum over the one around the mean of the values. Absent when all values are equal. |
| `degrees_of_freedom` | Points of a weight above 0, less parameters. When it is 0, `covariance` and `standard_error` are absent. |
| `covariance` | A row and a column for each parameter, in the order of `parameters`. |
| `linear` | `true` or `false`. |
| `method` | `qr`, `exact` or `levenberg-marquardt`. |
| `converged` | `true` with every result. `false` only with status `unsupported`, for a search that did not settle. |
| `iterations` | Steps of the search. Absent for a linear model. |
| `start` | The starting values that led to the result, as `{"a": 2, "k": 1}`. Absent for a linear model. |
| `ended_at` | Where a search ended that did not settle, in the same form. |
| `alternatives` | At most four, each with `parameters`, `sum_of_squares` and `better` (`true` or `false`). Absent when there are none. |
| `note` | The first of the alternatives in words. |
| `result_latex` | With `--exact` only. |

### Differential equations, numerically: `ndsolve`

```console
$ ferratica ndsolve "x' = y" "y' = -x - 2/3*(x^2-1)*y" t 0 30 --vars x,y --ic "x(0) = 1" --ic "y(0) = 0" --at 1
x(1) = 0.512847655, y(1) = -0.96920432
$ ferratica ndsolve "y'' + y = 0" y t 0 pi/2 --ic "y(0) = 0" --ic "y(pi/2) = 1" --at 1
y(1) = 0.841470985, y'(1) = 0.540302306
$ ferratica ndsolve "y' = y^2" y t 0 2 --ic "y(0) = 1" --at 1/3
y(0.3333333333333333) = 1.5
stopped at t = 0.9999999403456258: the solution grows without bound: y
$ ferratica ndsolve "y' = -y" y t 3 5 --ic "y(0) = 1"
y(5) = 0.006737947
$ ferratica ndsolve "x' = -7*x+7*y" "y' = 28*x-y-x*z" "z' = x*y-3*z" t 0 40 --vars x,y,z --ic "x(0) = 3" --ic "y(0) = 4" --ic "z(0) = 2" --at 25,40
x(25) = 0.6, y(25) = -5.7, z(25) = 23
x(40): no digit is certain, y(40): no digit is certain, z(40): no digit is certain
the solution is certain up to t = 29.3
```

`ndsolve` solves initial and boundary value problems for one equation or a system, of any order. The equations, `--vars` and `--ic` are written as for `dsolve`, and the two bounds of the interval follow the variable. The conditions may be outside the interval. With `--output json`, `values` has the solution at `--points` evenly spaced places (401 by default), listed in `t`, and `at` at the places of `--at`. `error_estimate` is an estimate of the largest error of the whole solution, from a second solution with another tolerance; it is not a bound. `errors`, beside the `values` in `at`, has the largest between the conditions and that place. Text output prints the digits that the error leaves. When a value has none, the problem is solved again with the tolerance `1e-12`, unless `--tolerance` is given; a value that still has none is not printed. `certain_to` is then the last place up to which the solution is known. A stiff problem is solved by an implicit method, and `method` says so. Where the solution stops before the upper bound, `reached` is the last place and `stopped` the reason. Conditions at different places are boundary values: one solution is then found, starting from `--start` if it is given, and a problem for which none is found is declined, which does not prove that there is none. `ferratica ndsolve --help` has the details.

### Matrices and systems of equations

Nine subcommands do exact linear algebra on a matrix given as `--matrix "[[a,b],[c,d]]"`, and `solve` takes a system of equations with `--vars`. All arithmetic is exact: entries are numbers, rational functions of symbols, and expressions with functions, roots and the imaginary unit `i`. A matrix is declined when it cannot be decided whether a pivot is 0. The matrix may be an expression, such as `"2*[[1,2],[3,4]]"`.

```console
$ ./ferratica inverse --matrix "[[1,2],[3,4]]"
[[-2, 1], [3/2, -1/2]]
$ ./ferratica inverse --matrix "[[a,b],[c,d]]"
[[d/(a*d - b*c), -b/(a*d - b*c)], [-c/(a*d - b*c), a/(a*d - b*c)]]
conditions: a*d - b*c != 0
$ ./ferratica inverse --matrix "[[1,2],[2,4]]"
unsupported: singular
$ ./ferratica rref --matrix "[[1,2,5],[3,4,6]]"
[[1, 0, -4], [0, 1, 9/2]]
$ ./ferratica nullspace --matrix "[[1,2],[2,4]]"
[[-2, 1]]
$ ./ferratica charpoly --matrix "[[2,1],[1,2]]"
lambda^2 - 4*lambda + 3
$ ./ferratica eigenvectors --matrix "[[2,1],[1,2]]"
eigenvalue 1, multiplicity 1: [[-1, 1]]
eigenvalue 3, multiplicity 1: [[1, 1]]
$ ./ferratica orthogonalize --matrix "[[1,1,0],[1,0,1]]"
[[sqrt(2)/2, sqrt(2)/2, 0], [sqrt(6)/6, -sqrt(6)/6, sqrt(6)/3]]
$ ./ferratica qr --matrix "[[3,1],[4,2]]"
q = [[3/5, -4/5], [4/5, 3/5]]
r = [[5, 11/5], [0, 2/5]]
$ ./ferratica jordan --matrix "[[3,1],[-1,1]]"
s = [[1, 1], [-1, 0]]
j = [[2, 1], [0, 2]]
$ ./ferratica linsolve --matrix "[[1,1],[1,-1]]" --rhs "[3,1]"
[2, 1]
$ ./ferratica linsolve --matrix "[[1,1],[2,2]]" --rhs "[3,6]"
[3, 0] + c1*[-1, 1]
$ ./ferratica linsolve --matrix "[[1,1],[2,2]]" --rhs "[c1,2*c1]"
[c1, 0] + c2*[-1, 1]
$ ./ferratica linsolve --matrix "[[1,1],[2,2]]" --rhs "[3,7]"
no solution
$ ./ferratica solve "x + y = 3" "x - y = 1" --vars x,y
x = 2, y = 1
$ ./ferratica solve "x^2 + y^2 = 2" "x = y" --vars x,y
x = -1, y = -1
x = 1, y = 1
$ ./ferratica solve "a*x - b*x*y = 0" "d*x*y - c*y = 0" --vars x,y
x = c/d, y = a/b
x = 0, y = 0
conditions: a != 0, b != 0, c != 0, d != 0
$ ./ferratica solve "1/x + y = 2" "x - y = 0" --vars x,y
x = 1, y = 1
$ ./ferratica solve "x*y = 0" "x^2 = 0" --vars x,y
x = 0, y free
$ ./ferratica solve "x*y = z" --vars x,y,z
x = z/y, y free, z free (y != 0)
x free, y = 0, z = 0
$ ./ferratica solve "1/(2*sqrt(x)) = l" "1/(2*sqrt(y)) = l" "x + y = 1" --vars x,y,l
x = 1/2, y = 1/2, l = sqrt(1/2)
$ ./ferratica solve "sin(x)/x = 0" "y = 1" --vars x,y
x = 2*n*pi, y = 1 (n != 0)
x = 2*n*pi + pi, y = 1
```

| Subcommand | Result |
|---|---|
| `inverse` | The inverse and the determinant. A singular matrix gives status `unsupported` with the reason `singular` |
| `rref` | The reduced row echelon form, the rank and the pivot columns, counted from 0 |
| `nullspace` | A basis of the vectors `v` with `A*v = 0`; an empty list when only the zero vector qualifies |
| `charpoly` | `det(lambda*I - A)`, the convention of the shell's `matrix_charpoly`. `--var t` names the variable |
| `eigenvectors` | Each distinct eigenvalue with its algebraic multiplicity and a basis of its eigenspace. Eigenvalues are written as `solve` writes roots, so the imaginary unit prints as `sqrt(-1)`. Eigenvalues with no expression in radicals are declined |
| `orthogonalize` | Gram-Schmidt on the rows: an orthonormal basis of the space they span. Rows that depend on the ones before them are left out. The symbols are real here |
| `qr` | `q` with orthonormal columns and `r`, upper triangular with a positive diagonal, with `A = q*r`. The columns of `A` must be independent. Mathematica's `QRDecomposition` gives the conjugate transpose of this `q` |
| `jordan` | The Jordan form: `s` and `j` with `A = s*j*s^(-1)`. `j` has a 1 above the diagonal inside a block. Checked by `A*s = s*j` before it is printed. An eigenvalue with no expression in radicals is declined |
| `linsolve` | The solutions of `A*x = b`, with `--rhs "[3,1]"`: one solution, none, or a particular solution plus a basis of the homogeneous solutions |
| `solve ... --vars x,y` | The solutions of a system. Every argument is then an equation |

**Conditions.** A symbol is never assumed to be non-zero. Whenever the computation divides by an expression that contains a symbol, or prints one in a denominator, the irreducible factors of that expression are listed as conditions, such as `a*d - b*c != 0`. The result holds for every complex value of the symbols that satisfies all of them. Where a condition fails the result may be different: the matrix may be singular, the rank lower, or the solution set infinite. The conditions are sufficient, not always necessary.

**Systems.** The list printed is always the complete solution set; solutions are complex, as for a single equation.

- A system that is *linear* in the unknowns is solved by row reduction. When there are infinitely many solutions, the arbitrary constants are the first of `c1`, `c2`, … that the input does not use, and `constants` lists them.
- A *polynomial* system is solved from a lexicographic Gröbner basis, one unknown at a time, and every solution is substituted into the equations and checked exactly. When there are infinitely many solutions, each family is one entry: the unknowns in `free` may take any value, and the others are expressions in them.
- *Denominators* with an unknown are cleared, and solutions at which one of them is zero are dropped.
- Equations that are polynomial in *functions* of the unknowns (a root, `exp`, `log`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan`) are solved by substitution when every step can be reversed. Roots and logarithms are the principal ones, so `sqrt(x) = -2` has no solution.

A system that cannot be solved completely is declined with status `unsupported` and the reason:

- equations that tie an unknown to a function of itself, such as `exp(x) = y` with `x + y = 1`. It has infinitely many complex solutions besides `x = 0, y = 1`;
- a root or logarithm whose principal value depends on a symbol or a free unknown;
- roots with no expression in radicals, and solutions that need a factorization over an algebraic extension;
- an exponent with a symbol, `abs`, and other functions;
- a system that reaches the work limit.

Nothing is solved numerically here. For one numeric solution, use `nsolve --vars`.

`--output json` prints one object. Exact values are strings in the input syntax, and `result` is the answer on one line.

| Field | Subcommands | Meaning |
|---|---|---|
| `matrix` | `inverse`, `rref`, `gradient`, `hessian`, `jacobian`, `diff` of a matrix | The resulting matrix, an array of rows of strings |
| `determinant` | `inverse` | The determinant of the input |
| `rank` | `rref`, `nullspace`, `linsolve` | The rank of the matrix, a number |
| `pivots` | `rref` | The pivot columns, counted from 0 |
| `basis` | `nullspace`, `linsolve`, `solve --vars` | Basis vectors: of the null space, or of the homogeneous solutions when there are infinitely many. Arrays of strings; for `solve --vars`, objects keyed by unknown |
| `variable`, `coefficients` | `charpoly` | The variable, and the coefficients from the constant term up; the last is `"1"` |
| `eigenspaces` | `eigenvectors` | One object for each distinct eigenvalue: `eigenvalue`, `multiplicity` (algebraic), `geometric_multiplicity`, and `basis` |
| `basis`, `orthogonal` | `orthogonalize` | The vectors with length 1, and a positive multiple of each without the root |
| `dependent_rows` | `orthogonalize` | The rows left out, counted from 0. Absent when there are none |
| `q`, `r` | `qr` | The two matrices, arrays of rows of strings |
| `s`, `j` | `jordan` | The two matrices, arrays of rows of strings |
| `blocks` | `jordan` | One object for each block of `j`, in the order of the diagonal: `eigenvalue` and `size` |
| `consistent` | `linsolve`, `solve --vars` | `false` when there is no solution |
| `solutions` | `linsolve`, `solve --vars` | The solutions; `[]` when there is none, and absent when `particular` and `basis` give them. For `linsolve`, arrays of strings; for `solve --vars`, objects keyed by unknown, such as `[{"x": "2", "y": "1"}]`, also for one unknown. A free unknown is its own value: `[{"x": "0", "y": "y"}]` |
| `free` | `solve --vars` | For each entry of `solutions`, the unknowns that may take any value: `[["y"], []]`. Absent when there are none |
| `solution_conditions` | `solve --vars` | For each entry of `solutions`, what it needs beyond `conditions`, of its free unknowns and integer parameters: `[["y != 0"], []]`. Absent when there is nothing |
| `parameters` | `solve --vars` | The integer parameters of general solutions, such as `["n"]`: any integer may be put for each. Absent when there are none |
| `particular` | `linsolve`, `solve --vars` | One solution of a linear system that has infinitely many. Every solution is `particular` plus a combination of `basis` |
| `constants` | `linsolve`, `solve --vars` | The arbitrary constants of that combination as `result` writes them, one for each vector of `basis`: `["c1"]` |
| `variables`, `method` | `solve --vars` | The unknowns in the order of `--vars`, and how the system was solved: `linear`, `groebner`, `substitution` (functions of the unknowns) or `single` (one equation in one unknown, solved as without `--vars`) |
| `conditions` | all | The conditions above, as strings. Absent when there are none |

Without `--vars`, `solve` takes one equation and one unknown and prints what it always printed.

### Assumptions

`--assume` says something about the symbols, and may be repeated. The flag is accepted by `simplify`, `trigsimp`, `integrate`, `defint`, `multint`, `limit`, `sum`, `series`, `solve`, `nsolve`, `dsolve`, `diff`, `gradient`, `hessian`, `jacobian`, `critical`, `minimize`, `maximize`, `nintegrate`, `laplace`, `ilaplace`, `expand`, `factor`, `apart` and `subs`.

```console
$ ./ferratica simplify "sqrt(a^2*b^4)" --assume "a < 0" --assume "b > 0"
-b^2*a
$ ./ferratica defint "sin(n*x)^2" x 0 pi --assume "n integer" --assume "n != 0"
(1/2)*pi
$ ./ferratica limit "exp(-a*x)" x oo --assume "a > 0"
0
$ ./ferratica solve "x^2 = 4" x --assume "x > 0"
[2]
```

| Write | Meaning |
|---|---|
| `x real`, `n integer` | The symbol is real, or an integer |
| `x positive`, `negative`, `nonnegative`, `nonpositive`, `nonzero`, `unit_interval` | The sign, in words; `unit_interval` is `-1 <= x <= 1` |
| `x > 0`, `a > 2*b`, `m != n` | Two expressions compared with `<`, `<=`, `>`, `>=` or `!=` |
| `0 < x < 1` | A chain of comparisons |
| `x > 0 and n integer` | Both; `or` and `not` are errors |
| `x = y + 1` | An equation. A symbol that it determines is replaced by its value |

Without an assumption, a symbol in `simplify` is any complex number. A comparison with `<`, `<=`, `>` or `>=` makes its symbols real; `!=` and `=` do not. An assumption about a constant such as `pi`, a word that is not in the table, and assumptions that are found to contradict each other are errors.

An answer holds at every point that the assumptions allow, and an expression that nothing can be said about is returned as it is. What each command does:

- `simplify` (which has a `--time-limit`, 20s unless given: the result is then the best form found so far, or the input, and JSON has `"time_limit_reached": true`) and `trigsimp` use the assumptions for `abs`, `sgn`, roots, logarithms, powers and multiples of `pi`.
- `defint` and `multint` use them for the signs of the other symbols and for integers, and `sum` for its conditions. A condition that follows from the assumptions is not repeated.
- `limit` uses them for the signs that decide the limit.
- `dsolve` uses them to choose between exponentials and `sin` and `cos`, also for a system (`--vars`).
- `integrate`, `series`, `solve`, `diff`, `gradient`, `hessian`, `jacobian`, `laplace`, `ilaplace`, `expand`, `factor`, `apart` and `subs` simplify the input or the result under them.
- `solve`, `nsolve` and `critical` leave out the solutions that an assumption about an unknown excludes: `x^2 = 4` with `x > 0` has the solution `2`. A solution for which this is not decided is listed with the condition that remains.
- `critical` uses them for the signs that classify a point, and `nintegrate` and `nsolve` for the values that equations such as `a = 2` give.
- `minimize` and `maximize` use them for the signs of the other symbols. What the variables have to satisfy goes into `--where`.

The variable of an integral, a sum, a limit, a series or a transform is bound in the problem, so an assumption about it is not used there. `diff` does use what is assumed about its variable: the derivative of `abs(x)` is `1` for `x > 0`.

With `--output json`, `assumptions` lists the assumptions as they were read, such as `["a > 0", "n integer"]`. It is absent when there are none.

### LaTeX in JSON output

With `--output json`, the algebra subcommands also give their results as LaTeX, so that a frontend can show the formula without typesetting the text itself. A frontend should render the LaTeX it is given and fall back to the text field only when the LaTeX field is absent.

```console
$ ./ferratica diff "x*sin(x)" x --output json
{"command":"diff","input":["x*sin(x)","x"],"status":"ok","result":"sin(x) + x*cos(x)","result_latex":"\\sin\\left(x\\right) + x \\cdot \\cos\\left(x\\right)","elapsed_seconds":0.000210268,"version":"..."}
```

`result_latex` is the value of `result`, typeset. Every other field that holds expressions has a partner whose name ends in `_latex`, with the same shape, the same length and the same order:

| Field | Beside | Subcommands |
|---|---|---|
| `result_latex` | `result` | all those listed below |
| `solutions_latex` | `solutions` | `solve`, `dsolve`, `diophantine`, `eigenvalues`, `linsolve`; objects keyed by unknown for `solve --vars` and `dsolve --vars` |
| `parameters_latex`, `constants_latex` | `parameters`, `constants` | `solve`, `dsolve`, `diophantine`; `constants_latex` also `linsolve` (`C1` is `C_{1}`) |
| `free_latex`, `solution_conditions_latex` | `free`, `solution_conditions` | `solve --vars` |
| `conditions_latex` | `conditions` | `sum`, `defint`, `multint`, `solve`, `dsolve`, `critical`, `gradient --direction` and the matrix subcommands. A condition is a relation, such as `r \neq 1`; an entry is `""` where `conditions` has `""` |
| `singular_solutions_latex` | `singular_solutions` | `dsolve` |
| `factor_latex`, `unit_latex` | `factor` in each entry of `factors`, and `unit` | `factor`; `factor_latex` also for `factorint` |
| `basis_latex` | `basis` | `groebner`, `nullspace`, `orthogonalize`, `linsolve`, `solve --vars` |
| `matrix_latex`, `determinant_latex` | `matrix`, `determinant` | `inverse`, `rref`; `matrix_latex` also `gradient`, `hessian`, `jacobian` and `diff` of a matrix. `matrix_latex` is an array of rows, one string per entry; the whole matrix is in `result_latex` as a `bmatrix` |
| `particular_latex` | `particular` | `linsolve`, `solve --vars` |
| `eigenvalue_latex`, `basis_latex` | `eigenvalue` and `basis` in each entry of `eigenspaces` | `eigenvectors` |
| `orthogonal_latex`, `q_latex`, `r_latex`, `s_latex`, `j_latex` | `orthogonal`, `q`, `r`, `s`, `j` | `orthogonalize`, `qr`, `jordan` |
| `eigenvalue_latex` | `eigenvalue` in each entry of `blocks` | `jordan` |
| `coefficients_latex` | `coefficients` | `charpoly` |
| `left_latex`, `right_latex` | `left`, `right` | `limit`, when the two-sided limit is `undefined` |
| `antiderivative_latex` | `antiderivative` | `defint` |
| `result_latex` in each entry of `steps` | `result` there | `multint` |
| `point_latex`, `value_latex`, `determinant_latex` | `point`, `value` and `determinant` in each entry of `points` | `critical` |
| `value_latex`, `approached_latex` | `value`, `approached` | `minimize`, `maximize`, for an exact answer |
| `point_latex`, `periodic_latex` | `point` and `periodic` in each entry of `points` | `minimize`, `maximize`, for an exact answer |

The subcommands are `apart`, `charpoly`, `critical`, `defint`, `det`, `diff`, `diophantine`, `discriminant`, `dsolve`, `eigenvalues`, `eigenvectors`, `expand`, `factor`, `factorint`, `fit` (with `--exact`), `gcd`, `gradient`, `groebner`, `hessian`, `hilbert`, `ilaplace`, `inverse`, `iztrans`, `jacobian`, `jordan`, `laplace`, `limit`, `linsolve`, `matrixexp`, `maximize`, `minimize`, `multint`, `nullspace`, `orthogonalize`, `qr`, `resultant`, `rref`, `series`, `simplify`, `solve`, `subs`, `sum`, `trigsimp` and `ztrans`. The numeric subcommands (`nsolve`, `nintegrate`, `compile`, `evalf`) have no LaTeX fields: their results are decimal numbers. `integrate` has its own field, `answer_latex`, in the same notation.

**What the LaTeX contains.** The expression alone: no `$`, `$$`, `\(` or `\[` around it, no left-hand side such as `y(t) =`, and no words. The JSON encoder escapes it, so a backslash arrives as `\\` in the JSON text and as one backslash after decoding; decode it with a JSON parser and pass the string to the renderer in display or inline mode. It uses only commands that KaTeX reads (`\frac`, `\sqrt`, `\left`, `\right`, `\cdot`, `\operatorname`, `\binom`, `\sum`, `\infty`, `bmatrix`, Greek letters and the named functions), and every example in the test suite is rendered with KaTeX 0.19 in strict mode.

**How it relates to the text.** The LaTeX is the same expression as the text field, read by the same parser and printed by the engine's LaTeX printer; nothing is simplified, expanded or reordered. A factorisation stays a product of its factors with their multiplicities, and a list keeps its order. Notation only is changed: `pi` is `\pi`, a name such as `C1` is `C_{1}`, a Greek name such as `alpha` is `\alpha`, `abs(x)` is `\left|x\right|`, `cbrt(x)` is `\sqrt[3]{x}`, `binomial(n, k)` is `\binom{n}{k}`, a list is in square brackets, and a sum over the roots of a polynomial is `\sum_{z \,:\, p(z) = 0}`.

**Infinity and undefined.** `oo` is `\infty` and `-oo` is `-\infty`. A result of `undefined` has no `result_latex`.

```console
$ ./ferratica limit "1/x^2" x 0 --output json
{"command":"limit","input":["1/x^2","x","0"],"status":"ok","result":"oo","result_latex":"\\infty","elapsed_seconds":0.000568746,"version":"..."}
$ ./ferratica limit "sin(1/x)" x 0 --output json
{"command":"limit","input":["sin(1/x)","x","0"],"status":"ok","result":"undefined","elapsed_seconds":0.001698855,"version":"..."}
```

**When a field is absent.** A LaTeX field is present only when the whole of its text field was typeset faithfully. There is never a placeholder or a partly typeset list: if one entry of a list cannot be typeset, the list has no partner at all. A field is absent when

- the status is not `ok`;
- the result is `undefined`, a sentence, or empty;
- the text contains a decimal number, a symbol that is not written in ASCII letters, digits, `_` and `$` (other than `π`), or `oo` inside a larger expression;
- a sum over roots is followed by further terms, so that its reach is not certain;
- the text is longer than 20,000 characters. The result itself is complete; only its LaTeX is left out.

**Lists.** A list result has the whole list in `result_latex` and one entry per solution in the partner field:

```console
$ ./ferratica solve "cos(x)=1/2" x --output json
{"command":"solve","input":["cos(x)=1/2","x"],"status":"ok","result":"[2*n*pi + 1/3*pi, 2*n*pi - 1/3*pi]","result_latex":"\\left[2 \\cdot n \\cdot \\pi + \\frac{1}{3} \\cdot \\pi, 2 \\cdot n \\cdot \\pi - \\frac{1}{3} \\cdot \\pi\\right]","solutions_latex":["2 \\cdot n \\cdot \\pi + \\frac{1}{3} \\cdot \\pi","2 \\cdot n \\cdot \\pi - \\frac{1}{3} \\cdot \\pi"],"parameters_latex":["n"],"solutions":["2*n*pi + 1/3*pi","2*n*pi - 1/3*pi"],"parameters":["n"],"elapsed_seconds":0.000229073,"version":"..."}
$ ./ferratica factor "12*k^3-5*k^2-6*k-1" --output json
{"command":"factor","input":"12*k^3-5*k^2-6*k-1","status":"ok","result":"(3*k + 1)*(4*k + 1)*(k - 1)","result_latex":"(3 \\cdot k + 1) \\cdot (4 \\cdot k + 1) \\cdot (k - 1)","unit_latex":"1","unit":"1","factors":[{"factor":"3*k + 1","factor_latex":"3 \\cdot k + 1","multiplicity":1},{"factor":"4*k + 1","factor_latex":"4 \\cdot k + 1","multiplicity":1},{"factor":"k - 1","factor_latex":"k - 1","multiplicity":1}],"elapsed_seconds":0.000925973,"version":"..."}
```

**Limits of the notation.** Products are written with `\cdot` throughout. Fractions are stacked wherever the text has a division, however deep. A name with several letters is printed upright as written, and a function the printer has no command for is set with `\operatorname`. `answer_latex` of `integrate` uses this notation too. It is never left out for an antiderivative: where a `_latex` field would be absent (a decimal number, a sum over roots inside a larger expression, a very long answer), `answer_latex` is typeset as it was before these fields existed, with names as written.

**Changed notation in `answer_latex`.** Up to version 0.1.5, `answer_latex` printed `abs(x)` as `\operatorname{abs}\left(x\right)`, `cbrt(x)` as `\operatorname{cbrt}\left(x\right)`, `C1` and Greek names as written, the imaginary unit as `(0 + 1i)`, and the condition of a sum over roots as text. It now prints `\left|x\right|`, `\sqrt[3]{x}`, `C_{1}`, `\alpha`, `i`, and `\sum_{z \,:\, p(z) = 0}`. The mathematics is the same; a program that compared `answer_latex` with a stored string needs the new string. Two forms that KaTeX rejected are gone as well: `\sech` and `\csch` are now `\operatorname{sech}` and `\operatorname{csch}` (also in `--output latex`), and a power of `exp` is `(e^{x})^{2}`.

## Writing expressions

| Write | Meaning |
|---|---|
| `+` `-` `*` `/` `^` | Arithmetic. `^` is power, and `2^3^2` means `2^(3^2)` |
| `2x`, `3(x+1)` | Implicit multiplication after a number |
| `0.5` | An exact fraction, 1/2 |
| `1e-7` | An exact fraction, 1/10000000: digits, `e` and digits without a space. `2e` and `2e - 7` hold Euler's number |
| `5!` | `factorial(5)`. `-3!` is `-(3!)`, and `2^3!` is `2^(3!)` |
| `e`, `pi`, `i` | Euler's number, π and the imaginary unit |
| `a`, `b`, `n`, `omega` | Any other name is a symbolic parameter |

### Functions

| Group | Names |
|---|---|
| Exponential and logarithm | `exp`, `log` or `ln` (natural logarithm) |
| Roots and absolute value | `sqrt`, `cbrt`, `abs` |
| Functions with a step | `sign`, `floor`, `ceiling`, `max`, `min`, `heaviside` |
| Functions by cases | `piecewise(x^2, x<0, x)`: `x^2` where `x<0`, and `x` elsewhere |
| Trigonometric | `sin` `cos` `tan` `sec` `csc` `cot` |
| Inverse trigonometric | `asin` `acos` `atan` ..., or `arcsin` `arccos` `arctan` ... |
| Hyperbolic and inverse | `sinh` `cosh` `tanh` `sech` `csch` `coth`, `asinh` `acosh` `atanh` ..., or `arcsinh` ... |
| Special functions | `erf(x)`, `polylog(n, x)`, `lambert_w(x)` |
| Algebraic functions | `RootOf(P, y)`: the function `y(x)` defined by `P(x, y) = 0` |

`RootOf` accepts curves that cannot be written with radicals. Section 7 of the [manual](manual.md#7-symbolic-integration) explains it, including how to select one branch.

### Common mistakes

| Input | What happens | Write instead |
|---|---|---|
| `x**2` | Parse error | `x^2` |
| `\|x\|` | Parse error | `abs(x)` |
| `xy` | One variable named `xy`, so `∫ xy dx` is `xy*x` | `x*y` |
| `sin x` | A variable named `sin` times `x` | `sin(x)` |
| `log2(x)` | `unsupported function log2` | `log(x)/log(2)` |
| A parameter called `e`, `i` or `pi` | Read as the constant | Use another letter |

## Gallery of integrals

Every answer here is the program's own output. All of them are in `x`, and you can run any of them with `./ferratica integrate "<integrand>" x`.

### Elementary antiderivatives

| Integrand | Answer |
|---|---|
| `1/(x^3+1)` | `(1/3)*log(1 + x) - (1/6)*log((1/3)*x^2 - (1/3)*x + 1/3) + 1/sqrt(3)*arctan((2*x - 1)/sqrt(3))` |
| `log(x)^2/x` | `(1/3)*log(x)^3` |
| `1/(x*log(x))` | `log(log(x))` |
| `exp(x^2)*(2*x^2+1)` | `x*exp(x^2)` |
| `1/(1+exp(x))` | `log(exp(x)/(exp(x) + 1))` |
| `exp(x)*sin(x)` | `exp(x)*(sin(x) - cos(x))/2` |
| `sin(x)^3*cos(x)^2` | `(-1/3)*cos(x)^3 + (1/5)*cos(x)^5` |
| `tan(x)^2` | `tan(x) - x` |
| `sec(x)` | `log(sec(x) + tan(x))` |
| `atan(x)` | `x*arctan(x) - (1/2)*log(1 + x^2)` |
| `cosh(x)^2` | `(1/4)*sinh(2*x) + (1/2)*x` |

### Roots and algebraic functions

| Integrand | Answer |
|---|---|
| `sqrt(x^2+1)` | `(1/2)*x*sqrt(1 + x^2) + (1/2)*arcsinh(x)` |
| `1/((x+1)*sqrt(x))` | `2*arctan(sqrt(x))` |
| `1/(x*sqrt(x^4+1))` | `(1/4)*log((sqrt(x^4 + 1) - 1)/(sqrt(x^4 + 1) + 1))` |
| `exp(x)/sqrt(1+exp(x))` | `2*sqrt(1 + exp(x))` |
| `RootOf(y^5+y-x,y)` | `(-1/3)*RootOf(y^5 + y - x, y)^2 + (5/6)*x*RootOf(y^5 + y - x, y)` |
| `(1+1/x)*RootOf(y^3+y-x-log(x),y)` | `(-1/4)*RootOf(y^3 + y - x - log(x), y)^2 + (3/4)*(x + log(x))*RootOf(y^3 + y - x - log(x), y)` |

The last two integrate functions defined only by an equation: `y⁵ + y = x` and `y³ + y = x + log(x)`.

### Symbolic parameters

| Integrand | Answer |
|---|---|
| `1/(a+b*x^2)` | `(1/b*arctan(x/sqrt(a/b)))/sqrt(a/b)` |
| `exp(a*x)*cos(b*x)` | `(exp(a*x)*(a*cos(b*x) + b*sin(b*x)))/(a^2 + b^2)` |
| `1/(x*sqrt(a+b*x))` | `(2*arctan(sqrt(a + b*x)/sqrt(-a)))/sqrt(-a)` |
| `x^n` | `(x*exp(n*log(x)))/(n + 1)` |

Parameters are treated as generic. An answer can fail at special values, such as `n = -1` in the last row.

### Special functions

| Integrand | Answer |
|---|---|
| `exp(x)/x` | `(Ei(x))` |
| `1/log(x)` | `li(x)` |
| `sin(x)/x` | `Si(x)` |
| `cos(x)/x` | `Ci(x)` |
| `exp(-x^2)` | `(sqrt(pi)/2)*erf(x)` |
| `exp(x)*erf(x)` | `erf(x)*exp(x) - erf(x - 1/2)*exp(1/4)` |
| `sin(x^2)` | `((1/sqrt(2/pi))*FresnelS(sqrt(2/pi)*x))` |
| `log(1-x)/x` | `-Li_2(x)` |
| `log(x)/(x+1)` | `(log(x)*log(1+x)+Li_2(-x))` |
| `x^a*exp(-x)` | `-GammaInc(a + 1, x)` |
| `1/sqrt(x^3+1)` | `x*Hypergeometric2F1(1/2, 1/3, 4/3, -(x^3))` |
| `sqrt(1-2*sin(x)^2)` | `EllipticE(x, 2)` |

### Proved non-elementary

| Integrand | Answer |
|---|---|
| `x^x` | `Non-elementary integral` |
| `exp(sin(x))` | `Non-elementary integral` |
| `exp(x)/(x^2+exp(x))` | `Non-elementary integral` |
| `1/(log(x)+exp(x))` | `Non-elementary integral` |
| `exp(x^3)*log(x)/(x+exp(x))` | `Non-elementary integral` |
| `RootOf(y^2-x^3-1,y)` | `Non-elementary integral` |

### Undecided

| Integrand | Answer |
|---|---|
| `exp(sin(x))*exp(2*x)` | `Undecided: no elementary antiderivative found` |
| `log(log(x))/(x+1)` | `Undecided: no elementary antiderivative found` |
| `sin(x)/(x^2+sin(x))` | `Undecided: no elementary antiderivative found` |

## The interactive shell

`./ferratica repl` starts a session. Type an expression to integrate it with respect to `x`, or type a command. An expression with no variable is evaluated numerically.

```console
>>> x*exp(x)
∫ x*exp(x) dx = (x - 1)*exp(x)
>>> int(log(x), x, 1, 2)
∫_{1}^{2} log(x) dx = 2*log(2) - 1
>>> diff(exp(x^2), x)
diff(exp(x^2), x) = 2*x*exp(x^2)
>>> set decimal places = 20
Decimal places set to 20
>>> sqrt(2)
1.41421356237309504880
```

Tab completes command names, and the up and down arrows recall history. History is kept between sessions in `ferratica/repl-history` inside your user cache directory. An internal failure in one command does not end the session.

### Integration commands

| Form | Meaning |
|---|---|
| `int(f, x)` | Indefinite integral |
| `int(f, x, a, b)` | Definite integral |
| `int(f, x, steps)` | Show the derivation |
| `int(f, x, trace)` or `int(f, x, trace=debug)` | Show what the engine did |

The bounds may be infinite (`oo`, `-oo`), and the integrand may have a pole or another singularity between them. A value that holds only for some values of the other symbols comes with the condition, and a divergent integral is reported as one:

```console
>>> int(x^2, x, 0, 1)
∫_{0}^{1} x^2 dx = 1/3
>>> int(exp(-x^2), x, -oo, oo)
∫_{-oo}^{oo} exp(-x^2) dx = sqrt(pi)
>>> int(1/(x+y), y, 1, 2)
∫_{1}^{2} 1/(x+y) dy = log(x + 2) - log(x + 1)
Note: this holds for x > -1.
>>> int(1/x, x, -1, 1)
∫_{-1}^{1} 1/x dx = undefined
Note: the integral diverges, and not to oo or -oo.
```

What `assume` says about the other symbols is taken as given: after `assume(x > 0)` the third answer has no note. It does not apply to the variable of integration. An integral without an antiderivative, or whose singular points cannot all be located, is refused with the reason. `defint(f, x, a, b)` and `iterated_integral` in the shell, and the [`defint`](#defint) and [`multint`](#multint) commands outside it, compute in the same way.

### Session commands

| Command | Effect |
|---|---|
| `help` | Overview |
| `help <command>` | Explanation, usage and example for one command, such as `help limit` |
| `help <topic>` | A topic page: `numeric`, `roots`, `polynomial`, `interp`, `quadrature`, `linear`, `ivp`, `approx`, `eigen`, `nonlinear`, `bvp`, `pde`, `complex`, `probability`, `number`, `calculus` or `geometry` |
| `set decimal places = N` | Digits for numerical results, 1 to 1000 (default 50) |
| `output text`, `output latex`, `output png` | Output format |
| `mode explicit`, `mode canonical`, `mode both` | How to write sums over roots |
| `settings` | Show current settings |
| `quit`, `exit`, `q` | Leave |

### What the commands cover

There are 1,218 command names, counting aliases. This table shows a sample of each area. In the shell, `help` gives an overview, and `help <topic>` lists one area, such as `help numeric`.

| Area | Examples |
|---|---|
| Differentiation and vector calculus | `diff`, `gradient`, `divergence`, `curl`, `hessian`, `jacobian`, `laplacian` |
| Limits, series and transforms | `limit`, `series`, `laplace`, `inverse_laplace`, `fourier_series` |
| Simplification and rendering | `simplify`, `expand`, `collect`, `trig_simplify`, `latex`, `from_latex` |
| Polynomial algebra | `factor`, `gcd`, `resultant`, `apart`, `groebner`, `solve`, `galois_group` |
| Differential equations | `dsolve`, `laplace_solve_ode`, `frobenius_solve` |
| Linear algebra | `matrix_inverse`, `matrix_rank`, `matrix_charpoly`, `smith_normal_form` |
| Number theory | `factorint`, `isprime`, `crt`, `euler_phi`, `pell`, `continued_fraction` |
| Algebraic structures | `gaussian_gcd`, `ideal_sum`, and commands for groups, fields, root systems and elliptic curves |
| Summation | `gosper_sum`, `zeilberger`, `wz_verify`, `sister_celine` |
| Complex analysis | `residue`, `laurent_series`, `residue_integral`, `roots_unity` |
| Differential geometry | `christoffel_symbols`, `riemann_curvature`, `ricci_tensor`, `wedge_product` |
| Probability and stochastic processes | `bayes_probability`, `markov_stationary_distribution` |
| Logic, graphs and codes | `truth_table`, `sat`, `graph_mst`, `graph_max_flow`, `hamming_distance` |
| Root finding | `nsolve`, `newton`, `bisection`, `laguerre`, `durand_kerner` |
| Interpolation and approximation | `lagrange_interp`, `natural_cubic_spline`, `pade_approx` |
| Numerical ODEs and PDEs | `rk4_ivp`, `rkf45_ivp`, `linear_bvp_fd`, `crank_nicolson`, `wave_equation_fd` |
| Optimisation | `lp_simplex_data`, `ip_branch_bound_data`, `steepest_descent_system` |
| Integral equations | `fractional_integral`, `volterra_solve`, `wiener_hopf` |
| Checking an answer | `verify` |

### A short tour

**Calculus**

```console
>>> limit((1+1/x)^x, x, infinity)
limit((1+1/x)^x, x, infinity) = exp(1)
>>> series(exp(x), x, 0, 5)
series(exp(x), x, 0, 5) = 1 + x + 1/2*x^2 + 1/6*x^3 + 1/24*x^4 + 1/120*x^5
>>> gradient(x^2*y, [x,y])
gradient(x^2*y, [x,y]) = [2*y*x, x^2]
>>> laplace(exp(-2*t), t, s)
laplace(exp(-2*t), t, s) = 1 / (s + 2)
>>> residue(exp(z)/z^2, z, 0)
residue(exp(z)/z^2, z, 0) = 1
```

**One-sided limits.** At a finite point, use `left` or `right` as the fourth argument in the REPL, as in `limit(abs(x)/x, x, 0, right)`. On the command line, use `--direction` with `left` (or `-`) or `right` (or `+`). Omit the flag for a two-sided limit or at `oo` and `-oo`.

```console
$ ferratica limit "abs(x)/x" x 0
undefined
$ ferratica limit "abs(x)/x" x 0 --direction right
1
$ ferratica limit "1/(x+2)" x -- -2 --direction left
-oo
```

With `--output json`, only directed requests include `direction` (`"left"` or `"right"`). When a two-sided result is `undefined`, Ferratica adds both one-sided values if available, such as `"left":"-1","right":"1"` for the first example. An undecided limit returns `unsupported` with a reason. Roots, logarithms and fractional powers use principal complex values, so even from the left `sqrt(x)` tends to zero at zero.

The rules cover quotients, products and differences with square roots, cube roots and rational powers of polynomials, at a point and at `oo` and `-oo`, and at infinity the absolute value of whatever has a limit there:

```console
$ ferratica limit "sqrt(x^2+1)/x" x -- -oo
-1
$ ferratica limit "sqrt(x^2+x)-x" x oo
1/2
$ ferratica limit "abs((2+k)*(-1+x)/(1+k))" k oo
abs(x - 1)
```

`--time-limit` stops a computation that has not finished (20s unless given; 0 means no limit). The computation also stops when it has taken 2 GiB of memory. Either way the limit is `unsupported`, which says nothing about it. So is a limit that was found only under a condition on a symbol (`sqrt(a*x^2+1)/x` at `oo` needs `a != 0`; the reason names the condition), and one where the function is unbounded and not real (`sqrt(x)` at `-oo`).

**Sums.** `sum` takes the summand, the index, and the two limits, both inclusive. The upper limit may be `oo`. The summand is a sum of *hypergeometric terms* in the index: rational functions, powers such as `r^k` or `3^(-k)` with a numeric or symbolic base, `factorial(a*k + b)` and `binomial(a*k + b, c*k + d)`, and products of these. Write `factorial(k)`, not `k!`.

```console
$ ferratica sum "k^2" k 1 n
1/3*n^3 + 1/2*n^2 + 1/6*n
$ ferratica sum "k*2^k" k 1 n
(n - 1)*2^(n+1) + 2
$ ferratica sum "k*factorial(k)" k 1 n
factorial(n+1) - 1
$ ferratica sum "a*r^k" k 0 n
(a*r^(n+1) - a)/(r - 1)
Note: this holds for r != 1.
```

A result that holds only for some values of the parameters is followed by a second line with the conditions. With `--output json` they are listed in `conditions`, which is absent when there are none:

```console
$ ferratica sum "a*r^k" k 0 n --output json
{"command":"sum","input":["a*r^k","k","0","n"],"status":"ok","result":"(a*r^(n+1) - a)/(r - 1)","conditions":["r != 1"],...}
```

With an upper limit of `oo`, the result is the limit of the partial sums, and it is given only when convergence is established. JSON adds `convergence`, which is `convergent`, `divergent` or `oscillating`:

```console
$ ferratica sum "9*(1/10)^k" k 1 oo
1
$ ferratica sum "k*3^(-k)" k 1 oo
3/4
$ ferratica sum "r^k" k 0 oo
-1/(r - 1)
Note: this holds for abs(r) < 1.
$ ferratica sum "1/k^2" k 1 oo
pi^2/6
$ ferratica sum "2^k" k 0 oo
oo
Note: the series diverges; its partial sums tend to oo.
$ ferratica sum "(-1)^(k+1)" k 1 oo
undefined
Note: the series diverges; its partial sums have no limit.
```

A divergent series is never given a finite value: `sum "2^k" k 0 oo` is `oo`, not the `-1` that the formula `1/(1 - r)` would give at `r = 2`. Every closed form is checked before it is printed, exactly, against the terms added one by one.

Ferratica declines a sum (`unsupported`, with the reason) rather than guess. That covers a summand that is not hypergeometric (`sin(k)`, `k^k`), a sum with no hypergeometric closed form (`sum "1/k" k 1 n`: there is no harmonic-number function), a convergent series whose value has no closed form here (`sum "1/k^3" k 1 oo`), a series whose convergence depends on a parameter in a way it cannot state (`sum "x^k/factorial(3*k)" k 0 oo`), and a summand with no value somewhere in the range. With two integer limits and no closed form, up to 5000 terms are added one by one: `sum "1/k" k 1 10` is `7381/2520`. Terms that are not rational numbers are added the same way, up to 100 of them, whatever the summand is: `sum "sin(n*x)/n" n 1 3` is `sin(x) + sin(2*x)/2 + sin(3*x)/3`. Known power series have their values, with the radius of convergence in `conditions`: `sum "x^k/factorial(k)" k 0 oo` is `exp(x)`, and `sum "x^k/k" k 1 oo` is `-log(1-x)` for `abs(x) < 1`.

**Differential equations.** Write the equation as an expression equal to zero:

```console
>>> dsolve(y'' - 3*y' + 2*y - exp(3*x), y, x)
dsolve(y'' - 3*y' + 2*y - exp(3*x), y, x) = {
  type = constant_coefficient_linear,
  order = 2,
  linear = true,
  characteristic = r^2 - 3*r + 2,
  forcing = exp(3*x),
  homogeneous_basis = [exp(2*x), exp(x)],
  homogeneous_solution = C1*(exp(2*x)) + C2*(exp(x)),
  particular_solution = (1/2)*exp(3*x),
  general_solution = y = exp(2*x)*C1 + exp(x)*C2 + (1/2)*exp(3*x)
}
```

Linear equations with constant coefficients are solved at any order. The characteristic polynomial is factored over the rationals; factors of degree one to four are solved exactly:

```console
$ ferratica dsolve "12*y''' - 5*y'' - 6*y' - y = 0" y t
y(t) = C1*exp(t) + C2*exp(-1/4*t) + C3*exp(-1/3*t)
$ ferratica dsolve "y'''' + 2*y'' + y = 0" y t
y(t) = C1*cos(t) + C2*sin(t) + C3*t*cos(t) + C4*t*sin(t)
$ ferratica dsolve "y''' + y' = sin(t)" y t
y(t) = C1 + C2*cos(t) + C3*sin(t) - 1/2*t*sin(t)
$ ferratica dsolve "y''' + y' = 0" y t --ic "y(0) = 1" --ic "y'(0) = 2" --ic "y''(0) = 3"
y(t) = 4 - 3*cos(t) + 2*sin(t)
$ ferratica dsolve "y''' + y' = 0" y t --ic "y(0) = 1" --ic "y'(0) = 2"
y(t) = C2*(-1 + cos(t)) + 1 + 2*sin(t)
```

Euler-Cauchy equations of any order are solved for `t > 0`, a linear equation with variable coefficients is solved by reduction of order when `--known` gives one solution of its homogeneous equation, and `--vars` solves a linear system with constant coefficients:

```console
$ ferratica dsolve "t^3*y''' - 3*t^2*y'' + 6*t*y' - 6*y = t^4*log(t)" y t
y(t) = C1*t^3 + C2*t^2 + C3*t + 1/6*t^4*log(t) - 11/36*t^4
$ ferratica dsolve "(t^2 - t)*y'' - t*y' + y = 0" y t --known t
y(t) = t*C1 + (log(t)*t + 1)*C2
$ ferratica dsolve "x' = 3*x - 4*y" "y' = x - y" t --vars x,y
x(t) = C1*(2*t*exp(t) + exp(t)) - 4*C2*t*exp(t)
y(t) = C1*t*exp(t) + C2*(-2*t*exp(t) + exp(t))
```

- A forcing function that is a sum of polynomials times exponentials, sines and cosines is handled by undetermined coefficients, resonance included. Other forcing functions are tried by variation of parameters, and the result is printed only when it satisfies the equation.
- `--ic` takes a derivative of any order (`y'''(0) = 1`). Fewer conditions than the order leave the remaining constants in the result. Redundant conditions are accepted. Conditions that no solution satisfies, and conditions at a point where the equation is not defined, are declined with the reason.
- With `--output json`, `order` is the order of the equation and `constants` lists the constants that remain.
- Ferratica declines (`unsupported`) when a characteristic factor has no exact roots here, and names the factor: `dsolve "y''''' - y' - y = 0" y t` reports `r^5 - r - 1`. It also declines coefficients with parameters unless one formula is valid for every value of them (`y''' - 3*a*y'' + 3*a^2*y' - a^3*y = 0` is solved, `y''' - a^3*y = 0` is not, because its three roots coincide at `a = 0`).
- An implicit solution that cannot be solved for `y` is the `result`, an equation, and the field `implicit`.
- The right side of a linear equation may have impulses, `dirac(t - p)`. Conditions at the moment of an impulse hold just before it, and `conditions` says so.
- For a Bernoulli equation the solution `y = 0`, which is outside the family, is printed on its own line and listed in `singular_solutions`; `conditions` says where the family is valid.

**Algebra**

```console
>>> factor(x^4 - 1, x)
factor(x^4 - 1, x) = (x + 1) * (x - 1) * (x^2 + 1)
>>> solve([x^2 + y^2 - 25, x - y - 1], [x, y])
solve([x^2 + y^2 - 25, x - y - 1], [x, y]) = [{x = -3, y = -4}, {x = 4, y = 3}]
>>> groebner([x^2 + y^2 - 1, x - y], [x, y], lex)
groebner([x^2 + y^2 - 1, x - y], [x, y], lex) = [x - y, 2*y^2 - 1]
>>> galois_group(x^3-2, x)
galois_group(x^3-2, x) = group=S3; order=6; solvable_by_radicals=true; irreducible cubic; discriminant=-108 is not a square
>>> matrix_inverse([[1,2],[3,4]])
matrix_inverse([[1,2],[3,4]]) = [[-2, 1], [3/2, -1/2]]
```

**Numbers**

```console
>>> factorint(360)
factorint(360) = 2^3 * 3^2 * 5
>>> crt([2, 3], [5, 7])
crt([2, 3], [5, 7]) = x ≡ 17 (mod 35)
>>> nsolve(cos(x) - x, 0.5)
nsolve(cos(x) - x, 0.5) = {p = 0.739085133215161, f(p) = 0, iterations = 5}
```

**Checking an antiderivative.** `verify(f, F, x)` differentiates `F` and compares it with `f`:

```console
>>> verify(x^2, (1/3)*x^3, x)
verify = true (✓ verified: D(integral) = integrand)
>>> verify(x^2, x^3, x)
verify = false (D(integral) ≠ integrand (numeric finite difference))
```

The [manual](manual.md) goes through these commands in more depth, with the worked examples from the first four chapters of Bronstein's book.

## Using it from Go

The integrator and the rest of the engine can be used as a computer algebra library in Go programs. The module is named `ferratica`, with no domain, so `go get` cannot fetch it. Point to a local checkout in your `go.mod`:

```text
module example

go 1.25

require ferratica v0.0.0

replace ferratica => /path/to/Ferratica
```

Import `ferratica/algebraic` as well as `ferratica/polynomial`, even though you do not call it. The blank import registers Trager's algorithm, which the engine needs for roots and algebraic functions.

```go
package main

import (
	"fmt"
	"log"
	"time"

	_ "ferratica/algebraic" // registers Trager's algorithm
	"ferratica/polynomial"
)

func main() {
	// Text in, text out.
	answer, err := polynomial.IntegrateString("x*exp(x)", "x")
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(answer)

	// The full result: status, meaning and certificate.
	opts := polynomial.DefaultIntegrateOptions()
	opts.TimeLimit = 30 * time.Second
	for _, f := range []string{
		"x/sqrt(x^4+10*x^2-96*x-71)",
		"x/sqrt(x^4+10*x^2-96*x-72)",
		"log(log(x))/(x+1)",
	} {
		out, err := polynomial.IntegrateExpr(f, "x", opts)
		if err != nil {
			log.Fatal(err)
		}
		verified := out.Certificate != nil && out.Certificate.Verified
		fmt.Printf("%s: %s, verified=%v\n", f, out.Semantics, verified)
	}

	// Check an antiderivative from anywhere.
	check := polynomial.VerifyByDifferentiation("x*exp(x)", "(x-1)*exp(x)", "x")
	fmt.Println(check.Verdict, check.Details)
}
```

It prints:

```text
(x - 1)*exp(x)
x/sqrt(x^4+10*x^2-96*x-71): proved_elementary, verified=true
x/sqrt(x^4+10*x^2-96*x-72): proved_non_elementary, verified=false
log(log(x))/(x+1): unsupported, verified=false
verified ✓ verified: D(integral) = integrand
```

### Main functions

All of these are in the `polynomial` package.

| Function | Purpose |
|---|---|
| `IntegrateString(expr, variable)` | Integrate and return the answer as text |
| `IntegrateStringWithParams(expr, variable, params)` | The same, with the symbolic parameters declared |
| `IntegrateStringWithRenderModeNote(...)` | Choose the output format, and get any "unverified" note separately |
| `IntegrateExpr(expr, variable, options)` | Return a structured `IntegrationOutcome` |
| `IntegrateSteps(expr, variable, mode)`, `RenderStepsText(report)` | The derivation behind `--steps` |
| `DefiniteIntegrateString(expr, variable, lower, upper)` | Definite integral |
| `VerifyByDifferentiation(integrand, integral, variable)` | Check an antiderivative |
| `DifferentiateString`, `SimplifyString`, `LimitString`, `SeriesString` | Other calculus operations |
| `NewConsoleTracer()` | Pass to an integration function to print the trace |

### Reading an `IntegrationOutcome`

Use `Semantics` to decide what a result means:

| `Semantics` | Meaning |
|---|---|
| `proved_elementary` | Elementary answer, certified |
| `elementary_pending_review` | Elementary answer that no check confirmed |
| `special_function_pending_review` | Answer in special functions that no check confirmed. It says nothing about whether an elementary antiderivative exists |
| `certified_special_function`, `certified_abelian_integral` | Certified answer in special functions, or as an integral on an algebraic curve |
| `proved_non_elementary` | Proof that no elementary antiderivative exists. `Status` is `partial` when an elementary part was found and the rest is certified non-elementary |
| `partial_residual` | Part of the integral was found and nothing is proved about the rest, which `Residuals` holds when it was recorded |
| `unsupported_special_function`, `unsupported` | No proof either way |

Four traps:

- **Do not read the verdict from `Formatted`.** For an undecided integral this field can still say "Non-elementary integral", which there is only an internal marker. `IntegrateString` returns the correct wording.
- **An `unsupported` result can still carry an answer.** It is one the engine could not certify.
- **For a `VerificationResult`, use `Verdict`, not `Valid`.** `Valid` is also true when the check was skipped.
- **`TimeLimit` is cooperative.** It is checked between stages, so one long operation can run past it. For a hard limit, run the integration in a separate process and kill it.

## How it works

### The idea

Liouville's theorem says that if $f$ has an elementary antiderivative, it has one of a very restricted form:

$$
\int f\,dx = v + \sum_i c_i \log(u_i)
$$

where $v$ lies in the same field of functions as $f$, the $c_i$ are algebraic constants, and the $u_i$ are in that field extended by those constants. The Risch algorithm searches this form systematically. Either it finds $v$ and the logarithms, or it reaches an equation with no solution, which proves that no elementary antiderivative exists.

### The pipeline

```mermaid
flowchart TD
    A["Input text"] --> B["Parse<br/>lexer, parser, ast"]
    B --> C["Rewrite, and try theorem-backed patterns"]
    C --> D["Build the differential field<br/>exp, log, tan and algebraic generators"]
    D --> E["Integrate, from the top generator down"]
    E -->|"exp, log, tan"| F["Bronstein<br/>polynomial package"]
    E -->|"roots, algebraic curves"| G["Trager<br/>algebraic package"]
    E -->|"rational functions"| H["Hermite reduction and logarithmic part"]
    F --> I["Check by differentiation"]
    G --> I
    H --> I
    C --> I
    I --> J["Answer, proof of non-elementarity, or undecided"]
```

1. **Parse** the text into a syntax tree.
2. **Rewrite** it into a convenient form, and try patterns whose answer follows from a theorem.
3. **Build the field.** Each new `exp`, `log`, `tan` or root becomes a generator over the ones before it. The structure theorems (Bronstein, Chapter 9) decide whether it is really new or depends on the others.
4. **Integrate** from the top generator down. Each kind of generator has its own algorithm, and each passes a smaller problem to the level below.
5. **Check** the result by differentiating it, and write it back in the radicals the input used.

### Transcendental generators

| Generator $t$ | Condition | Source |
|---|---|---|
| Primitive, such as `log(x)` | $Dt$ lies in the field below | Bronstein §5.8 |
| Hyperexponential, such as `exp(x)` | $Dt/t$ lies in the field below | Bronstein §5.9 |
| Hypertangent, such as `tan(x)` | $Dt/(1+t^2)$ lies in the field below | Bronstein §5.10 |
| Nonlinear | $Dt$ has degree 2 or more in $t$ | Bronstein §5.11 |
| None left: rational functions of `x` | $Dx = 1$ | Bronstein Chapter 2 |

They share the same main steps: Hermite reduction removes repeated poles (§5.3), the residue criterion finds the logarithms (§5.6), and what remains leads to a Risch differential equation $Dy + fy = g$ (Chapter 6) or a related problem with parameters (Chapter 7).

### Algebraic functions

For an integrand on an algebraic curve, the `algebraic` package follows Trager's thesis:

1. Check that the curve is a valid model, and simplify it.
2. Compute an integral basis.
3. Use Hermite reduction to remove repeated poles at finite places, then reduce the poles at infinity.
4. If the curve has genus 0, change to a rational parameter and integrate a rational function instead, where a suitable parameter is found.
5. Otherwise compute the residues. Each group of residues gives a divisor, which is a set of points with multiplicities.
6. Decide whether some multiple of that divisor is the divisor of a function. If so, that function is the argument of the logarithm. Riemann-Roch spaces and torsion bounds from reduction modulo primes answer this.
7. If no multiple works, and that is proved, the integral is not elementary.

Step 6 is what separates the two integrals at the top of this page.

Integrands that mix a root with `exp` or `log` use Bronstein's 1990 extension of the same method.

### How answers are checked

The program does not trust its own routes. A candidate answer is differentiated and compared with the integrand:

- **Exactly** where possible, by algebra in the differential field.
- **Numerically** where an exact comparison is not available, such as for sums over roots and special functions. The derivative is compared at sample points in the complex plane. This is strong evidence but not a proof.

A few routes skip that check, because they prove their answer by construction: for example, one that proves a partial-fraction identity exactly and integrates its terms in closed form. An answer that passed no check is printed with a note, as described under [Reading the answer](#reading-the-answer).

A route that finds nothing reports "not handled", which is kept separate from "proved non-elementary". An empty search never turns into a negative verdict.

Roots and logarithms use principal branches. Identities such as $\sqrt{a}\sqrt{b} = \sqrt{ab}$ hold only in some regions, so the engine tracks where it merged roots and undoes that in the final answer.

## Repository layout

### Code

| Path | Contents |
|---|---|
| [`main.go`](main.go) | Entry point |
| [`cmd/`](cmd) | Command line, interactive shell and demo |
| [`polynomial/`](polynomial) | The engine: differential fields, transcendental integration, special functions, verification, and the code behind most shell commands |
| [`algebraic/`](algebraic) | Integration of algebraic functions: curves, integral bases, divisors, Riemann-Roch spaces |
| [`parser/`](parser), [`lexer/`](lexer), [`ast/`](ast) | Reading expressions |
| [`internal/odesolve/`](internal/odesolve) | Numerical methods for differential equations, behind `ndsolve` |
| [`internal/loadbudget/`](internal/loadbudget) | Scales time limits in tests that run in parallel |

In December 2026 this came to about 650,000 lines of Go, plus about 320,000 lines of tests. `polynomial` holds roughly four fifths of the non-test code.

### Documentation

The user manual is [`manual.md`](manual.md).

## Testing

For a quick check that your setup works, run the small packages. They finish in seconds:

```bash
go test ./parser ./lexer ./ast ./internal/...
```

To run one test, name it. Add `-v`, or the output of a passing test is hidden:

```bash
go test ./algebraic -run 'TestName' -count=1 -v
```

The larger suites take a while. `algebraic` takes 7 to 20 minutes, depending on the machine:

```bash
go test ./algebraic -count=1 -timeout 0
```

```bash
go test ./cmd/... -count=1 -timeout 0
```

### Things that go wrong

- **Do not run `go test ./polynomial` whole.** It took 108 minutes with `-short`, and some of its timing-sensitive tests failed on unchanged code. Run the tests you need with `-run`.
- **Run one suite at a time.** Some tests have time limits, and a busy machine makes them fail.
- **Stopping `go test` does not stop its test program.** The compiled `*.test` process keeps running in the background and slows everything after it, so stop it too.
- **Some slow tests are off by default.** Set `BL_SLOW_TESTS=1` to include them.
- **`TestAFFPhase0CorpusFixture` in `algebraic` fails here.** It checks that the source scans its corpus cites are present, and those scans are not part of this repository.

## Benchmarks

### The RUBI integration test suite

The main benchmark is the integration test suite of [RUBI](https://rulebasedintegration.org/), the rule-based integrator: 72,944 integrals in 562 suites, split into 26 batches. This is the last full run, on 14 December 2026:

| Result | Cases | Share | Meaning |
|---|---:|---:|---|
| `PASS` | 69,297 | 95.0% | The answer was verified |
| `UNDECIDED` | 3,070 | 4.2% | No answer and no proof |
| `NONELEMENTARY` | 521 | 0.7% | Reported non-elementary |
| `ERROR` | 49 | 0.07% | The integrator returned an error |
| `DIFFER` | 7 | 0.01% | An answer that the check did not confirm |

No case timed out, in integration or in the check.

Of the 3,647 cases that did not pass, RUBI has an answer for only 8. It marks the other 3,639 as integrals it cannot do either.

This corpus has guided development, so it measures progress, not performance on new problems. The corpus and the tools that run it are not part of this repository.

### Against other systems

In December 2026 the engine was compared with other systems on integrals graded the same way. The figures are the share of integrals with an answer that passed the check:

| Test set | Integrals | This project | Mathematica 14 | FriCAS 1.3.10 | Maple 2024 | SymPy 1.12 | Maxima 5.47 | Giac 1.9.0 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Abbasi's extra tests (held out) | 13,672 | 94.7% | 95.2% | 90.9% | 88.5% | 71.8% | 69.9% | 67.7% |
| Abbasi's RUBI rows outside our corpus (held out) | 20,829 | 91.4% | 89.2% | 47.2% | 65.8% | 18.1% | 30.3% | 38.2% |
| Abbasi's RUBI rows in our corpus | 71,861 | 94.7% | 91.6% | 59.4% | 75.4% | 25.4% | 41.8% | 43.2% |

Read these with care:

- **The grader is this project's own verifier.** "Not verified" does not mean wrong.
- **Some answers were accepted on numerical evidence only:** 9.5% of ours on the extra tests. Counting only the rest, FriCAS and Mathematica come out ahead of this project there.
- **Only this project was run here for this table.** The other answers and their times come from Nasser Abbasi's published database, recorded on a different machine. Answers that took more than 60 seconds count as timeouts for every system.
- **Half of the integrals finish in under 0.2 seconds, but the slow ones are slow.** On the extra tests, a tenth took more than 7.5 seconds (0.7 for FriCAS) and 2.7% hit the 60-second limit.
- **The machine matters at the time limit.** This run used an 8-core x86-64 Linux machine. There this project runs about 2.6 times slower than on the Apple M4 of an earlier run. More rows reach the 60-second limit (2.7% of the extra tests, against 1.7% on the M4), and it verifies 80 fewer (0.6 points). On the M4 it led Mathematica on the extra tests by 20 rows.
- **By Abbasi's own A/B/C/F grades,** against RUBI's optimal antiderivatives, this project gets A on 72.6% of the extra tests and Mathematica on 87.6%.
  - More of this project's answers are over twice the optimal size (B: 16.3% against 6.0%).
  - More are root sums, which his rules grade C when the optimal antiderivative has none (C: 5.8% against 1.6%).

## Known limits

**The Risch algorithm is not fully implemented.** For large classes of integrands the engine either finds the answer or proves there is none. Outside them it returns `Undecided`, sometimes for integrals that do have an elementary answer. The main gaps:

- Roots mixed with several levels of `exp` and `log`, in some cases.
- Curves whose residues need a general algebraic number field, and some singular curves.
- Deciding torsion (step 6 [above](#algebraic-functions)) when no exact bound applies.
- Some coupled systems of differential equations.

Other limits:

- **Time.** There is no time limit by default, and some integrals take minutes, especially those with many symbolic parameters.
- **Definite integrals** cover fewer cases than indefinite ones, and few with infinite limits.
- **Bessel functions, and the gamma function of `x`,** are not accepted in an integrand.
- **Special values of parameters** are not listed. `∫ x^n dx` does not mention `n = -1`.
- **Some answers are longer than they need to be.** They are not always simplified as a person would.

## Environment variables

| Variable | Used by | Effect |
|---|---|---|
| `BL_OUTPUT_IMAGE_DIR` | `--output png` | Directory for the image files |
| `BL_SLOW_TESTS=1` | Tests | Include the slow tests |
| `BL_PREEXACT_DECISIONS=1` | Debugging | Print to standard error which early routes were accepted or rejected |
| `BL_PREEXACT_DECISIONS_FILE` | Debugging | Append the same lines to a file |

The code reads more `BL_*` switches for debugging particular algorithms. To list them:

```bash
git grep -niE 'env\("BL_' -- '*.go'
```

## Development

Ferratica is published from a private development repository. Each publish replaces the files here, so a change committed to this repository directly is overwritten by the next one. Comments of the form `Ferratica-<id>` refer to issues in the development repository's tracker.

AI coding agents do the development, under human direction, to these rules:

- **Correctness comes before speed, and speed before convenience.** Each algorithm is to be implemented completely, as its source describes it. Where it is not yet, that is a documented deviation.
- **Every algorithm cites its source.** The code is to name the theorem and page it implements.
- **No special cases added just to pass a test.** A fix is to cover the whole family of integrals, and so are its tests.
- **Declining is not a proof.** "Non-elementary" is reported only with a certificate.
- **Every deviation from the published algorithm is to be documented** where it happens: what is incomplete, why, and what the correct version would do.

## Troubleshooting

| Problem | Cause and fix |
|---|---|
| `unexpected token STAR` | You wrote `**`. Use `^` |
| `unsupported function ...` | The function is not supported, or is misspelt. See [Functions](#functions) |
| The shell complains about `(` or expands `*` | Put the expression in quotes |
| The answer contains a variable such as `xy` or `sin` | You left out `*` or the brackets. See [Common mistakes](#common-mistakes) |
| An integral runs for minutes | It may be a hard case. Press Ctrl+C to stop it. Using numbers in place of symbolic parameters often helps |
| `--output png` fails | Install `pdflatex` and ImageMagick, or use `--output latex` |
| In Go, `Formatted` says `Non-elementary integral` but the command line says `Undecided` | Use `Semantics`. See [Reading an `IntegrationOutcome`](#reading-an-integrationoutcome) |
| Roots are not integrated in your own Go program | Add the blank import of `ferratica/algebraic` |

If you get a wrong answer, keep the exact command and its output, and check it with `verify(f, F, x)` in the shell. `--trace=debug` helps to show which route produced it.

## Mathematical sources

The integrator follows these sources, and the code cites the theorem and page behind each step.

| Topic | Source |
|---|---|
| Transcendental integration | M. Bronstein, *Symbolic Integration I: Transcendental Functions*, 2nd ed. |
| Algebraic integration | B. Trager, *Integration of Algebraic Functions*, PhD thesis |
| Roots mixed with `exp` and `log` | M. Bronstein, *Integration of Elementary Functions*, J. Symbolic Computation 9 (1990) |
| Algebraic integration, revisited | D. Schultz, *Trager's Algorithm for Integration of Algebraic Functions Revisited*, preprint |
| Integral bases | M. van Hoeij, J. Symbolic Computation 18 (1994) |
| Error functions and logarithmic integrals | Singer, Saunders and Caviness, *An Extension of Liouville's Theorem on Integration in Finite Terms*, SIAM J. Comput. 14 (1985) |
| Degree bounds for parallel integration | H. Du and C. Raab, J. Symbolic Computation 130 (2025) |
| Riemann-Roch spaces | F. Hess, J. Symbolic Computation 33 (2002) |
| Function fields | H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed. |
| Elliptic curves | J. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed. |
| Field theory and independence of radicals | S. Lang, *Algebra*, 3rd ed.; M. Kneser, Acta Arithmetica 26 (1975) |
| Branches of roots and logarithms | R. Corless and D. Jeffrey, *The Unwinding Number*, SIGSAM Bulletin 30 (1996) |
| Factoring polynomials | M. van Hoeij, J. Number Theory 95 (2002) |
| Polynomial greatest common divisors | W. S. Brown, J. ACM 18 (1971), and others |
| Cylindrical algebraic decomposition | G. Collins (1975); McCallum, Parusiński and Paunescu (2019) |
| Polylogarithms | E. Panzer (2015); Duhr, Gangl and Rhodes (2012) |
| Special functions | *NIST Digital Library of Mathematical Functions*, chapters 7 and 15; *NIST Handbook*, chapter 16 |

## Licence and copyright

Ferratica is released under the [PolyForm Noncommercial License 1.0.0](LICENSE). You may use, change and share it for any noncommercial purpose, such as personal study, research or a hobby project, and the noncommercial organizations the licence lists (charities, educational institutions, public research organizations, government institutions and others) may use it too. The licence grants no right to use it for a commercial purpose. Anyone who passes on a copy must pass on the licence terms (or their URL) and its `Required Notice:` line.

Its direct dependencies keep their own licences: [cobra](https://github.com/spf13/cobra) is under Apache 2.0, and [readline](https://github.com/chzyer/readline) under MIT.
