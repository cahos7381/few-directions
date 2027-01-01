/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Algebraic.MixAlgCapacity

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Passing from outer shells to all prescribed cardinalities. -/

namespace ComplexGap

namespace MixedMahler

open Wulff Real Polynomial
open scoped Topology Pointwise

variable {d r n k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x u : ℂ} {P : ℤ[X]}

open Shape
variable {D j f w : ℕ} {Q : Fin D → ℂˣ} {T E : Finset ℂ} {a y : ℂ} {κ : ℝ}

open Two

def cost (d w f : ℕ) (P : ℤ[X]) (κ : ℝ) := ((w:ℝ)/f)*log (Two.M P)*κ*(d:ℝ)^d

theorem cost_limit (hd : 1≤d) (w f s : ℕ) (P : ℤ[X]) (κ : ℝ) :
    Tendsto (fun M : ℕ => (price d M+s/(M:ℝ)^2)^d*(w*log (Two.M P)*(volume d κ M/f)))
      atTop (𝓝 (cost d w f P κ)) := by
  have h := (Shape.target hd ((w:ℝ)/f) (log (Two.M P)) κ s).mul_const (d:ℝ)
  have h₀ : (d:ℝ)≠0 := by positivity
  have he : (w:ℝ)/f*log (Two.M P)*κ*(d:ℝ)^(d-1)*d=cost d w f P κ := by
    unfold cost
    rw [mul_assoc,←pow_succ,Nat.sub_add_cancel hd]
  rw [he] at h
  apply h.congr
  intro M
  rw [div_mul_cancel₀ _ h₀]
  ring

variable {M : ℕ} {α V l : ℝ}

theorem fixed (F : Wulff.Data S Q r) (B : Shift u f F.w w) (ha : Allowed S Q)
    (hx : x∈levels Q m) (hu : x*u∈levels Q m)
    (hp : ∀ z∈phases f,x*z∈levels Q m) (hi : Infinite u) (hf : 0<f)
    (hP : P≠0) (hz : aeval u P=0)
    (hM : 1≤M) (hα : 0≤α) (hV : 0≤V)
    (hg : ∀ᶠ n : ℕ in atTop,∃ j : ℕ,(n:ℝ)*(size Q (j+1)-size Q j) ≤ α*size Q j ∧
      size Q (j+buffer F B m)≤V*(n:ℝ)^(d+1))
    (ht : (α+S.card/(M:ℝ))^(d+1)*(w*log (Two.M P)*(V/f))<l) (s : ℕ) :
    ∀ᶠ k : ℕ in atTop,∀ W : Finset ℂ,W.card≤s →
      ∃ A : Finset ℂ,W⊆A ∧ A.card=k ∧ (((joint S A).card:ℝ)/k)^(d+1)*log k<l := by
  let C := α*V*size Q (buffer F B m)
  let J := max 1 (max V (↑(B.R*(F.c*M):ℕ):ℝ))
  have hC : 0≤C := mul_nonneg (mul_nonneg hα hV) (size_pos ..).le
  have hJ : 1≤J := le_max_left ..
  have h₁ : V≤J := (le_max_left ..).trans (le_max_right ..)
  have h₂ : (↑(B.R*(F.c*M):ℕ):ℝ)≤J := (le_max_right ..).trans (le_max_right ..)
  let φ := fun n : ℕ => α+S.card/(M:ℝ)+S.card*((s:ℝ)+1)/n
  have hφ : Tendsto φ atTop (𝓝 (α+S.card/(M:ℝ))) := by
    simpa only [φ,add_zero] using
      (vanishes (S.card*((s:ℝ)+1))).const_add (α+S.card/(M:ℝ))
  have hM₀ := log_nonneg (M_one hP)
  have hscale := scale d 0
    (by positivity : 0≤w*log (Two.M P)*(V/f))
    (G_nonneg w P.natDegree hC hJ) (L_ge d w P.natDegree hC) hφ
    (hg.and (Eventually.of_forall (fun _ => by unfold φ;positivity))) ht
  filter_upwards [hscale,eventually_ge_atTop s] with k hk hsk
  obtain ⟨hk,n,hn,⟨j,hp',hs⟩,hcap,hscore⟩ := hk
  intro W hW
  obtain ⟨Y,h₀,hy,hI⟩ := blocks F B hx hu hp hi hf hP hz hn hM hα hJ h₁ h₂ hp' hs
  have hn₀ : 1≤n := by omega
  have hcap' := enough hk hn₀ h₀ (hy.trans hcap)
  have hp₀ := Nat.mul_pos (card_pos.mpr (show (levels Q j).Nonempty from ⟨_,Wulff.one Q j⟩))
    (card_pos.mpr (show Y.Nonempty from ⟨_,h₀⟩))
  obtain ⟨A,hA,hk',hj⟩ := Shape.fill S hn₀ hp₀ (by positivity : 0≤α+S.card/(M:ℝ))
    (hW.trans hsk) hcap' (Shape.many ha hI h₀ hM hp')
  refine ⟨A,hA,hk',lt_of_le_of_lt ?_ hscore⟩
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  apply hj.trans
  unfold φ
  gcongr

theorem priced (F : Wulff.Data S Q r) (B : Shift u f F.w w) (ha : Allowed S Q)
    (hx : x∈levels Q m) (hu : x*u∈levels Q m)
    (hp : ∀ z∈phases f,x*z∈levels Q m) (hi : Infinite u) (hf : 0<f)
    (hP : P≠0) (hz : aeval u P=0)
    (hd : 1≤d) (hκ : 0<κ) (hg : Growth Q d κ) (ht : cost d w f P κ<l) (s : ℕ) :
    ∀ᶠ k : ℕ in atTop,∀ W : Finset ℂ,W.card≤s →
      ∃ A : Finset ℂ,W⊆A ∧ A.card=k ∧ (((joint S A).card:ℝ)/k)^d*log k<l := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨N,hN,ht⟩ := ((eventually_ge_atTop 1).and
      ((cost_limit hd w f S.card P κ).eventually (gt_mem_nhds ht))).exists
    have hm : 1≤N^2 := Nat.one_le_pow 2 N hN
    rw [←Nat.cast_pow] at ht
    exact fixed F B ha hx hu hp hi hf hP hz hm (by unfold price;positivity)
      (by unfold volume;positivity) (hg.window hκ hN (buffer F B m)) ht s

end MixedMahler

end ComplexGap

end Directions.Critical
