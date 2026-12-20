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
$ ./ferratica integrate "exp(sin(x))" x
Undecided: no elementary antiderivative found
$ ./ferratica integrate "arctan(x+sqrt(x^2+1))" x
x*arctan(x + sqrt(x^2 + 1)) - (-1/2)*log((sqrt(x^2 + 1) - x)/((sqrt(x^2 + 1) - x)^2 + 1))
Note: unverified: the verifier skipped this answer or could not certify it.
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
ferratica nsolve ["lhs = rhs"] [x] [--start x0 | --interval a,b]
ferratica nintegrate [expression] [x] [a] [b]
ferratica inverse|rref|nullspace|charpoly|eigenvectors --matrix "[[..],[..]]"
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

A value is printed only when it is established. Otherwise the integral is declined, with the reason, and the exit status is still 0:

```console
$ ./ferratica defint "1/x^2" x -- -1 1
unsupported: definite integration requires limit/singularity analysis for this integrand
```

Declining says nothing about the integral: it may converge or diverge. `--output json` prints one object with these fields:

| Field | Meaning |
|---|---|
| `input` | The four arguments |
| `status` | `ok`; `unsupported` when the integral is declined; `error` when an argument cannot be read (exit status 1) |
| `result` | The exact value, in the input syntax. Empty unless the status is `ok` |
| `value` | The numeric value, `{"re": "...", "im": "..."}` with 25 significant digits, as `evalf` prints it. Absent when the result has a free symbol or a function `evalf` cannot evaluate, such as `arcsin(1)` |
| `antiderivative` | The verified antiderivative the value was computed from. Absent for the method `curated_family` |
| `method` | How the value was established (below) |
| `error` | The reason, for `unsupported` and `error` |
| `elapsed_seconds`, `version` | As for `integrate` |

| `method` | Meaning |
|---|---|
| `curated_family` | The integrand and bounds matched a definite-integral family of the exact library. Most answered integrals over `[0, oo)` are of this kind |
| `ftc` | `F(b) - F(a)`, after structural rules found no possible singularity of the integrand and no possible discontinuity of the antiderivative `F` on the interval. The value was also compared with a numerical quadrature of the integrand, which can only reject it |
| `ftc_jump_corrected` | `F` may jump inside the interval. Every jump was located and subtracted with one-sided limits, and the value agreed with a numerical quadrature |
| `ftc_entire` | `F(b) - F(a)` with symbolic parameters, for an integrand and antiderivative that are entire in the variable (polynomials, `exp`, `sin`, `cos`, `sinh`, `cosh`). The formula then holds for every value of the bounds |

These are declined:

- a possible singularity of the integrand on the interval: a divisor that may vanish, a logarithm of a possibly non-positive argument, or `tan`, `cot`, `sec` or `csc` of the variable. This includes convergent cases such as `1/sqrt(x)` on `[0, 1]`;
- a divisor that depends on the variable, when a bound is not a rational number, for example `1/(2+cos(x))` on `[0, 2*pi]`;
- an antiderivative whose discontinuities cannot all be located, for example one written with `tan(x/2)`;
- an infinite bound, unless a family of the exact library matches: `exp(-x)` on `[0, oo)` is answered, and `1/(1+x^2)` or `exp(-x^2)` over an infinite range is not;
- symbolic parameters outside the entire case, for example `exp(a*x)` on `[0, 1]`, whose antiderivative divides by `a`;
- an integrand with no verified antiderivative;
- a value that disagrees with a numerical check. Real odd roots are the known case: `x^(1/3)` on `[-1, 1]` is declined, because the numeric values use the principal (complex) cube root of a negative number.

`--time-limit` stops a computation that has not finished (20 seconds unless given; `0` means no limit). The integral is then `unsupported`.

### Numeric answers: `nsolve` and `nintegrate`

When there is no exact answer, these two commands give a numeric one. Both print text by default and one JSON object with `--output json`. A number is printed only when the method established it; otherwise the status is `unsupported` and the reason is given.

`nsolve` finds roots of an equation in one unknown. The equation may contain no other symbol.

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

`nintegrate`, or `nint` for short, integrates over a finite interval. The bounds are expressions with a real value, and a negative bound goes after `--`.

```console
$ ./ferratica nintegrate "exp(-x^2)*cos(x^3)" x 0 "pi^(1/3)"
0.701565695632942
$ ./ferratica nint "sin(x)/x" x 0 1
0.946083070367183
$ ./ferratica nintegrate "exp(x)" x -- -1 1
2.3504023872876
$ ./ferratica nintegrate "1/x" x -- -1 1
unsupported: the integrand has no real value at x = 0, between the bounds: division by zero
```

The method is adaptive Gauss-Kronrod quadrature (the 7-point and 15-point rules). The JSON object has `value`, `method`, `error_estimate` and `evaluations`. The error estimate is the sum over the panels of the difference between the two rules. It is an estimate, not a bound, and the value is printed with only the digits it supports. A pole inside the interval or at a bound, a complex-valued integrand and an infinite bound are declined.

Both commands evaluate the function in the 256-bit arithmetic of `evalf`, with its functions (special functions included) and its principal branches, and round each value to float64. The iteration and the quadrature sums are float64, so no result carries more than the 17 digits of a float64. `ferratica nsolve --help` and `ferratica nintegrate --help` give the exact acceptance rules.

### Matrices and systems of equations

Six subcommands do exact linear algebra on a matrix given as `--matrix "[[a,b],[c,d]]"`, and `solve` takes a system of equations with `--vars`. All arithmetic is exact: entries are rational numbers, symbols, and rational functions of symbols. An entry with a radical, a function or the imaginary unit `i` is declined.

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
$ ./ferratica linsolve --matrix "[[1,1],[1,-1]]" --rhs "[3,1]"
[2, 1]
$ ./ferratica linsolve --matrix "[[1,1],[2,2]]" --rhs "[3,6]"
[3, 0] + c1*[-1, 1]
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
```

| Subcommand | Result |
|---|---|
| `inverse` | The inverse and the determinant. A singular matrix gives status `unsupported` with the reason `singular` |
| `rref` | The reduced row echelon form, the rank and the pivot columns, counted from 0 |
| `nullspace` | A basis of the vectors `v` with `A*v = 0`; an empty list when only the zero vector qualifies |
| `charpoly` | `det(lambda*I - A)`, the convention of the shell's `matrix_charpoly`. `--var t` names the variable |
| `eigenvectors` | Each distinct eigenvalue with its algebraic multiplicity and a basis of its eigenspace. Eigenvalues are written as `solve` writes roots, so the imaginary unit prints as `sqrt(-1)`. Eigenvalues with no expression in radicals are declined |
| `linsolve` | The solutions of `A*x = b`, with `--rhs "[3,1]"`: one solution, none, or a particular solution plus a basis of the homogeneous solutions |
| `solve ... --vars x,y` | The solutions of a system. Every argument is then an equation |

**Conditions.** A symbol is never assumed to be non-zero. Whenever the computation divides by an expression that contains a symbol, or prints one in a denominator, the irreducible factors of that expression are listed as conditions, such as `a*d - b*c != 0`. The result holds for every complex value of the symbols that satisfies all of them. Where a condition fails the result may be different: the matrix may be singular, the rank lower, or the solution set infinite. The conditions are sufficient, not always necessary.

**Systems.** A system that is linear in the unknowns is solved by row reduction. A polynomial system with finitely many solutions is solved from a lexicographic Gröbner basis, one unknown at a time, and every solution is substituted into the equations and checked exactly; solutions are complex, as for a single equation. The list printed is always the complete solution set. A system that cannot be solved completely is declined with status `unsupported`: a polynomial system with infinitely many solutions, roots with no expression in radicals, an unknown in a denominator, and equations that are not polynomial (`sin`, `exp`, a root of an unknown). Nothing is solved numerically.

`--output json` prints one object. Exact values are strings in the input syntax, and `result` is the answer on one line.

| Field | Subcommands | Meaning |
|---|---|---|
| `matrix` | `inverse`, `rref` | The resulting matrix, an array of rows of strings |
| `determinant` | `inverse` | The determinant of the input |
| `rank` | `rref`, `nullspace`, `linsolve` | The rank of the matrix, a number |
| `pivots` | `rref` | The pivot columns, counted from 0 |
| `basis` | `nullspace`, `linsolve`, `solve --vars` | Basis vectors: of the null space, or of the homogeneous solutions when there are infinitely many. Arrays of strings; for `solve --vars`, objects keyed by unknown |
| `variable`, `coefficients` | `charpoly` | The variable, and the coefficients from the constant term up; the last is `"1"` |
| `eigenspaces` | `eigenvectors` | One object for each distinct eigenvalue: `eigenvalue`, `multiplicity` (algebraic), `geometric_multiplicity`, and `basis` |
| `consistent` | `linsolve`, `solve --vars` | `false` when there is no solution |
| `solutions` | `linsolve`, `solve --vars` | Present when the solutions are finitely many; `[]` when there is none. For `linsolve`, arrays of strings; for `solve --vars`, objects keyed by unknown, such as `[{"x": "2", "y": "1"}]`, also for one unknown |
| `particular` | `linsolve`, `solve --vars` | One solution, when there are infinitely many. Every solution is `particular` plus a combination of `basis` |
| `variables`, `method` | `solve --vars` | The unknowns in the order of `--vars`, and `linear` or `groebner` |
| `conditions` | all | The conditions above, as strings. Absent when there are none |

Without `--vars`, `solve` takes one equation and one unknown and prints what it always printed.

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
| `parameters_latex`, `constants_latex` | `parameters`, `constants` | `solve`, `dsolve`, `diophantine` (`C1` is `C_{1}`) |
| `conditions_latex` | `conditions` | `sum`, `solve`, `dsolve` and the matrix subcommands. A condition is a relation, such as `r \neq 1`; an entry is `""` where `conditions` has `""` |
| `singular_solutions_latex` | `singular_solutions` | `dsolve` |
| `factor_latex`, `unit_latex` | `factor` in each entry of `factors`, and `unit` | `factor`; `factor_latex` also for `factorint` |
| `basis_latex` | `basis` | `groebner`, `nullspace`, `linsolve`, `solve --vars` |
| `matrix_latex`, `determinant_latex` | `matrix`, `determinant` | `inverse`, `rref`. `matrix_latex` is an array of rows, one string per entry; the whole matrix is in `result_latex` as a `bmatrix` |
| `particular_latex` | `particular` | `linsolve`, `solve --vars` |
| `eigenvalue_latex`, `basis_latex` | `eigenvalue` and `basis` in each entry of `eigenspaces` | `eigenvectors` |
| `coefficients_latex` | `coefficients` | `charpoly` |
| `left_latex`, `right_latex` | `left`, `right` | `limit`, when the two-sided limit is `undefined` |
| `antiderivative_latex` | `antiderivative` | `defint` |

The subcommands are `apart`, `charpoly`, `defint`, `det`, `diff`, `diophantine`, `discriminant`, `dsolve`, `eigenvalues`, `eigenvectors`, `expand`, `factor`, `factorint`, `gcd`, `groebner`, `hilbert`, `ilaplace`, `inverse`, `iztrans`, `laplace`, `limit`, `linsolve`, `nullspace`, `resultant`, `rref`, `series`, `simplify`, `solve`, `subs`, `sum`, `trigsimp` and `ztrans`. The numeric subcommands (`nsolve`, `nintegrate`, `compile`, `evalf`) have no LaTeX fields: their results are decimal numbers. `integrate` has its own field, `answer_latex`, in the same notation.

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
| `e`, `pi`, `i` | Euler's number, π and the imaginary unit |
| `a`, `b`, `n`, `omega` | Any other name is a symbolic parameter |

### Functions

| Group | Names |
|---|---|
| Exponential and logarithm | `exp`, `log` or `ln` (natural logarithm) |
| Roots and absolute value | `sqrt`, `cbrt`, `abs` |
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
| `exp(-x^2)` | `(sqrt(pi)/2)*erf((2*x)/(2))` |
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
| `exp(x)/(x^2+exp(x))` | `Non-elementary integral` |
| `1/(log(x)+exp(x))` | `Non-elementary integral` |
| `exp(x^3)*log(x)/(x+exp(x))` | `Non-elementary integral` |
| `RootOf(y^2-x^3-1,y)` | `Non-elementary integral` |

### Undecided

| Integrand | Answer |
|---|---|
| `exp(sin(x))` | `Undecided: no elementary antiderivative found` |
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

Definite integrals are more limited than indefinite ones. The shell refuses an integral it cannot justify, such as one across a pole:

```console
>>> int(x^2, x, 0, 1)
∫_{0}^{1} x^2 dx = 1/(3)
>>> int(1/x, x, -1, 1)
Error: definite integration requires limit/singularity analysis for this integrand
```

Most integrals with an infinite limit are refused too, apart from simple ones such as `int(x*exp(-x), x, 0, infinity)`, which gives `Gamma(2)`. For rational functions over the whole real line, try `residue_integral`:

```console
>>> residue_integral(1/(1+x^2), x)
residue_integral(1/(1+x^2), x) = pi
```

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

Ferratica declines a sum (`unsupported`, with the reason) rather than guess. That covers a summand that is not hypergeometric (`sin(k)`, `k^k`), a sum with no hypergeometric closed form (`sum "1/k" k 1 n`: there is no harmonic-number function), a convergent series whose value has no closed form here (`sum "1/k^3" k 1 oo`), a series whose convergence depends on a parameter in a way it cannot state (`sum "x^k/factorial(k)" k 0 oo`), and a summand with no value somewhere in the range. With two integer limits and no closed form, up to 5000 terms are added one by one: `sum "1/k" k 1 10` is `7381/2520`.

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

Euler-Cauchy equations of any order are solved for `t > 0`, a linear equation with variable coefficients is solved by reduction of order when `--known` gives one solution of its homogeneous equation, and `--vars` solves a first-order linear system with constant coefficients:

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
