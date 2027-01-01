/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SquareGains
public import Power31.Angular.SmoothInput

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# A bounded second difference controls deviation from the endpoint chord
-/

variable {a b n m i j t c u v w k l z y C A B N M : ℕ} {f : ℕ → ℝ}
  {p q d e g α β ρ H δ D : ℝ} {R : ℝ → ℝ} {T : Table} {P : Finset ℂ}


theorem second_sup (h : α ≤ β) (hα : R α = 0) (hβ : R β = 0)
    (hb : ∀ s, α ≤ s → s ≤ β → |R s| ≤ d)
    (hs : ∀ s r, 0 ≤ r → α ≤ s-r → s+r ≤ β → |R (s-r)-2*R s+R (s+r)| ≤ e) :
    ∀ s, α ≤ s → s ≤ β → |R s| ≤ e := by
  let X := {x : ℝ | ∃ t, α ≤ t ∧ t ≤ β ∧ x=|R t|}
  have hx : X.Nonempty := ⟨_,α,le_rfl,h,rfl⟩
  have hb' : BddAbove X := by
    refine ⟨d,?_⟩
    rintro _ ⟨t,ht,ht',rfl⟩
    exact hb t ht ht'
  have hsup (t : ℝ) (ht : α ≤ t) (ht' : t ≤ β) :
      |R t| ≤ sSup X := le_csSup hb' ⟨t,ht,ht',rfl⟩
  have hstep : sSup X ≤ (sSup X+e)/2 := by
    refine csSup_le hx ?_
    rintro _ ⟨t,ht,ht',rfl⟩
    rcases le_total (t-α) (β-t) with h'|h'
    · have ha := hs t (t-α) (by linarith) (by linarith) (by linarith)
      rw [show t-(t-α)=α by ring,hα,abs_le] at ha
      have hc := abs_le.mp (hsup (t+(t-α)) (by linarith) (by linarith))
      rw [abs_le]
      constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2]
    have ha := hs t (β-t) (by linarith) (by linarith) (by linarith)
    rw [show t+(β-t)=β by ring,hβ,abs_le] at ha
    have hc := abs_le.mp (hsup (t-(β-t)) (by linarith) (by linarith))
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hc.1,hc.2]
  exact fun s h₁ h₂ => (hsup s h₁ h₂).trans (by linarith only [hstep])

theorem second_affine (h : α < β) (h₁ : 1/3 ≤ α) (h₂ : β ≤ 2/3)
    (hwidth : β-α ≤ 2*(1/2^32))
    (hb : ∀ s, 0 ≤ R s ∧ R s ≤ 1)
    (hs : ∀ s r, 0 ≤ r → r ≤ 1/2^32 → 1/3 ≤ s-r → s+r ≤ 2/3 →
      |R (s-r)-2*R s+R (s+r)| ≤ e) :
    ∃ p q : ℝ, ∀ s, α ≤ s → s ≤ β → |R s-(p*s+q)| ≤ e := by
  let p := (R β-R α)/(β-α)
  let q := R α-p*α
  let U := fun s => R s-(p*s+q)
  have hα : U α=0 := by unfold U q;ring
  have hβ : U β=0 := by
    have h₃ : p*(β-α) = R β-R α := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
    unfold U q
    linarith only [h₃]
  refine ⟨p,q,second_sup (R:=U) (d:=1+|p|+|q|) h.le hα hβ ?_ ?_⟩
  · intro s hl hr
    have h₃ : |p*s| ≤ |p| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩)
    unfold U
    rw [abs_le]
    have h₄ := abs_le.mp h₃
    constructor <;> linarith only [h₄.1,h₄.2,(hb s).1,(hb s).2,le_abs_self q,neg_le_abs q]
  intro s r hr hl hu
  have h₃ := hs s r hr (by linarith) (by linarith) (by linarith)
  have he : U (s-r)-2*U s+U (s+r) = R (s-r)-2*R s+R (s+r) := by
    unfold U
    ring
  rwa [he]

theorem offset_flat (f : ℕ → ℝ) (ha : a ≤ i) (hn : i ≤ a+n) :
    |rel f a n (f i) - ((i:ℝ)-a)/n| ≤ flat f a n := by
  have h := le_flat f a (show i-a ≤ n by omega)
  rwa [Nat.add_sub_of_le ha,Nat.cast_sub ha] at h

theorem affine_residual {x y z r t : ℝ} (hxy : |x| ≤ e)
    (hy : |y| ≤ e) (hz : |z| ≤ e) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : r = x-y-t*(z-y)) : |r| ≤ 4*e := by
  have h₁ := mul_le_of_le_one_left (abs_nonneg (z-y)) ht'
  have h₂ : |z-y| ≤ 2*e := by
    rw [abs_le] at hz hy ⊢
    constructor <;> linarith only [hz.1,hz.2,hy.1,hy.2]
  have h₃ : |t*(z-y)| ≤ 2*e := by
    rw [abs_mul,abs_of_nonneg ht]
    exact h₁.trans h₂
  rw [abs_le] at hxy hy h₃
  rw [h,abs_le]
  constructor <;> linarith only [hxy.1,hxy.2,hy.1,hy.2,h₃.1,h₃.2]

theorem flat_of_affine (hf : Monotone f) (hn : 0 < n) (hm : 0 < m)
    (hspan : f b < f (b+m))
    (h : ∀ i, b ≤ i → i ≤ b+m →
      |p*rel f a n (f i)+q-((i:ℝ)-a)/n| ≤ e) :
    flat f b m ≤ 4*((n:ℝ)/m)*e := by
  apply flat_le
  intro j hj
  let L := fun t => rel f a n (f t)
  let D := fun t : ℕ => p*L t+q-((t:ℝ)-a)/n
  let θ := rel f b m (f (b+j))
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨ht,ht'⟩ := rel_bound hf (Nat.le_add_right b j) (Nat.add_le_add_left hj b)
  have hrel : θ*(L (b+m)-L b) = L (b+j)-L b := by
    unfold L θ rel
    rw [←sub_div,←sub_div,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,←mul_div_assoc,
      div_mul_cancel₀ _ (sub_pos.mpr hspan).ne']
  have he : ((m:ℝ)/n)*(θ-(j:ℝ)/m) = D (b+j)-D b-θ*(D (b+m)-D b) := by
    unfold D
    push_cast
    rw [mul_sub,show ((m:ℝ)/n)*(j/m) = j/n by field_simp]
    simp only [div_eq_mul_inv]
    linarith only [congrArg (fun u => p*u) hrel]
  have h₁ := affine_residual (h _ (Nat.le_add_right b j) (by omega)) (h b le_rfl (by omega))
    (h (b+m) (by omega) le_rfl) ht ht' he
  rw [abs_mul,abs_of_pos (show (0:ℝ)<(m:ℝ)/n by positivity)] at h₁
  calc
    _ = ((n:ℝ)/m) * (((m:ℝ)/n)*|θ-(j:ℝ)/m|) := by
      rw [←mul_assoc,div_mul_div_cancel₀ hp.ne',div_self hn'.ne',one_mul]
    _ ≤ ((n:ℝ)/m)*(4*e) := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = _ := by ring

end Directions.BandGap.Lift.Polar
