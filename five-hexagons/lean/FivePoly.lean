import FiveBase

/-! Rational lower bounds on the endpoint slacks.
The rational parameter r is tan(f/2). We multiply each bound by 1+r². -/
namespace Hex5
noncomputable section

def gapPoly (y : ℝ) : ℝ :=
  y*(2065/10000+y*(215/1000+y*(18/1000+y*(1/100))))
def ca (r : ℝ) : ℝ := 1-r^2
def sa (r : ℝ) : ℝ := 2*r
def den (r : ℝ) : ℝ := 1+r^2

def slackZero (y r : ℝ) : ℝ :=
  847/1000*ca r-6434/10000*sa r-(6883/10000-gapPoly y)*den r

def slackNegL (y r : ℝ) : ℝ :=
  (gapPoly y/2+866/1000*y)*den r+889/10000*2*r^2-53/50*sa r

def slackMinusL (y r : ℝ) : ℝ :=
  -89/1000*2*r^2-8461/10000*sa r + gapPoly y*(ca r/2+866/1000*sa r)
    +y*(866/1000*ca r-sa r/2)

def slackMinusP (y r : ℝ) : ℝ :=
  889/10000*2*r^2-8461/10000*sa r + gapPoly y*(6691/10000*ca r+7431/10000*sa r)
    +y*(7431/10000*ca r-6692/10000*sa r)

def slackPlusP (y r : ℝ) : ℝ :=
  889/10000*2*r^2+8459/10000*sa r + gapPoly y*(6691/10000*ca r-7432/10000*sa r)
    -y*(7432/10000*ca r+6692/10000*sa r)

def slackPlusP' (y r : ℝ) : ℝ :=
  slackPlusP y r+9781/10000*sa r-208/1000*ca r

def slackPlusL (y r : ℝ) : ℝ :=
  -89/1000*2*r^2+1845/1000*sa r-y*(8661/10000*ca r+sa r/2)

def slackPosL (y r : ℝ) : ℝ :=
  889/10000*2*r^2+8459/10000*sa r+(gapPoly y/2-8661/10000*y)*den r

def slackPosL' (y r : ℝ) : ℝ :=
  -1336/10000*ca r+10551/10000*sa r+889/10000*den r+
    (gapPoly y/2-8661/10000*y)*den r

def ratio (y : ℝ) : ℝ :=
  if y ≤ 1/4 then 227/500*y else 4/125+8/25*y

end
end Hex5
