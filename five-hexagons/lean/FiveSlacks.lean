import FiveEdge

/-! Pass from the rational certificates to the actual trigonometric constants. -/
namespace Hex5
noncomputable section
open Real

lemma Arc.gap_mul {x y u v : ℝ} (a : Arc x y) (hu : u ≤ v) (hv : 0 ≤ v) :
    gapPoly y*u ≤ (D-x)*v :=
  (mul_le_mul_of_nonneg_left hu a.gap_nonneg).trans (mul_le_mul_of_nonneg_right a.gap_bound hv)

namespace Arc
variable {x y r : ℝ} (a : Arc x y) (b : Certified y r)
include a b

lemma scaled_zero :
    y/10000 ≤ (q*cos P+m*sin P)*ca r-(m*cos P-q*sin P)*sa r-(x-h)*den r := by
  have ht := b.atZero
  unfold slackZero at ht
  have hv : x-h ≤ 6883/10000-gapPoly y := by linarith only [a.gap_bound,D_bounds.2,h_bounds.1]
  linarith only [ht, mul_le_mul_of_nonneg_right hv (den_pos r).le,
    mul_le_mul_of_nonneg_right tail_const.1 b.ca_pos.le,
    mul_le_mul_of_nonneg_right tail_const.2 b.sa_pos]

lemma scaled_negL :
    y/10000 ≤ ((D-x)/2+h*y)*den r+q*2*r^2-m*sa r := by
  have ht := b.atNegL
  unfold slackNegL at ht
  have hv : gapPoly y/2+866/1000*y ≤ (D-x)/2+h*y :=
    add_le_add (by linarith only [a.gap_bound]) (mul_le_mul_of_nonneg_right h_bounds.1.le a.hy)
  unfold m
  linarith only [ht,mul_le_mul_of_nonneg_right hv (den_pos r).le,
    mul_le_mul_of_nonneg_right q_bounds.1.le (sq_nonneg r)]

lemma scaled_minusL :
    y/10000 ≤ -q*2*r^2-C*sa r+(D-x)*(ca r/2+h*sa r)+y*(h*ca r-sa r/2) := by
  have ht := b.atMinusL
  unfold slackMinusL at ht
  have hp := a.gap_mul
    (show ca r/2+866/1000*sa r ≤ ca r/2+h*sa r by
      linarith only [mul_le_mul_of_nonneg_right h_bounds.1.le b.sa_pos])
    (by have := b.ca_pos; have := b.sa_pos; have := h_pos; positivity)
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_bounds.1.le b.ca_pos.le) a.hy
  linarith only [ht,hp,hh,mul_le_mul_of_nonneg_right C_bounds.2.le b.sa_pos,
    mul_le_mul_of_nonneg_right q_bounds.2.le (sq_nonneg r)]

lemma scaled_minusP :
    y/10000 ≤ q*2*r^2-C*sa r+(D-x)*(cos P*ca r+sin P*sa r)+y*(sin P*ca r-cos P*sa r) := by
  have ht := b.atMinusP
  unfold slackMinusP at ht
  have hp := a.gap_mul (add_le_add
    (mul_le_mul_of_nonneg_right cosP_bounds.1.le b.ca_pos.le)
    (mul_le_mul_of_nonneg_right sinP_bounds.1.le b.sa_pos))
    (by have := b.ca_pos; have := b.sa_pos
        have : 0 < cos P := by linarith [cosP_bounds.1]
        have : 0 < sin P := by linarith [sinP_bounds.1]
        positivity)
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_right sinP_bounds.1.le b.ca_pos.le)
    (mul_le_mul_of_nonneg_right cosP_bounds.2.le b.sa_pos)) a.hy
  linarith only [ht,hp,hh,mul_le_mul_of_nonneg_right C_bounds.2.le b.sa_pos,
    mul_le_mul_of_nonneg_right q_bounds.1.le (sq_nonneg r)]

lemma scaled_plusP :
    slackPlusP y r ≤ q*2*r^2+C*sa r+
      (D-x)*(cos P*ca r-sin P*sa r)-y*(sin P*ca r+cos P*sa r) := by
  have hp := a.gap_mul (sub_le_sub
    (mul_le_mul_of_nonneg_right cosP_bounds.1.le b.ca_pos.le)
    (mul_le_mul_of_nonneg_right sinP_bounds.2.le b.sa_pos)) b.phi_cp
  have hh := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right sinP_bounds.2.le b.ca_pos.le)
    (mul_le_mul_of_nonneg_right cosP_bounds.2.le b.sa_pos)) a.hy
  unfold slackPlusP
  linarith only [hp,hh,mul_le_mul_of_nonneg_right C_bounds.1.le b.sa_pos,
    mul_le_mul_of_nonneg_right q_bounds.1.le (sq_nonneg r)]

lemma scaled_plusP' (hs : E ≤ phi r) :
    y/10000 ≤ q*2*r^2+C*sa r+(D-x)*(cos P*ca r-sin P*sa r)
      -y*(sin P*ca r+cos P*sa r)+cos E*sa r-sin E*ca r := by
  have ht := b.atPlusP' (b.phi_ge hs)
  unfold slackPlusP' at ht
  linarith only [ht,a.scaled_plusP b,
    mul_le_mul_of_nonneg_right cosE_bounds.1.le b.sa_pos,
    mul_le_mul_of_nonneg_right sinE_bounds.2.le b.ca_pos.le]

lemma scaled_plusL :
    y/10000 ≤ -q*2*r^2+(h*D+1/2)*sa r+(D-x)*(ca r/2-h*sa r)-y*(h*ca r+sa r/2) := by
  have ht := b.atPlusL
  unfold slackPlusL at ht
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_bounds.2.le b.ca_pos.le) a.hy
  linarith only [ht,hh,mul_nonneg (sub_nonneg.mpr a.upper) b.phi_ca,
    mul_le_mul_of_nonneg_right DH_bound b.sa_pos,
    mul_le_mul_of_nonneg_right q_bounds.2.le (sq_nonneg r)]

lemma scaled_posL (hs : phi r ≤ E) :
    y/10000 ≤ q*2*r^2+C*sa r+((D-x)/2-h*y)*den r := by
  have ht := b.atPosL (b.phi_le hs)
  unfold slackPosL at ht
  have hv : gapPoly y/2-8661/10000*y ≤ (D-x)/2-h*y :=
    sub_le_sub (by linarith only [a.gap_bound]) (mul_le_mul_of_nonneg_right h_bounds.2.le a.hy)
  linarith only [ht,mul_le_mul_of_nonneg_right hv (den_pos r).le,
    mul_le_mul_of_nonneg_right C_bounds.1.le b.sa_pos,
    mul_le_mul_of_nonneg_right q_bounds.1.le (sq_nonneg r)]

lemma scaled_posL' (hs : E ≤ phi r) :
    y/10000 ≤ (q*cos E-m*sin E)*ca r+(q*sin E+m*cos E)*sa r+
      q*den r+((D-x)/2-h*y)*den r := by
  have ht := b.atPosL' (b.phi_ge hs)
  unfold slackPosL' at ht
  have hv : gapPoly y/2-8661/10000*y ≤ (D-x)/2-h*y :=
    sub_le_sub (by linarith only [a.gap_bound]) (mul_le_mul_of_nonneg_right h_bounds.2.le a.hy)
  linarith only [ht,mul_le_mul_of_nonneg_right hv (den_pos r).le,
    mul_le_mul_of_nonneg_right edge_const.1 b.ca_pos.le,
    mul_le_mul_of_nonneg_right edge_const.2 b.sa_pos,
    mul_le_mul_of_nonneg_right q_bounds.1.le (den_pos r).le]

end Arc
end
end Hex5
