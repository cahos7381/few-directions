module

public import Addenda.Configurations.PeriodRangeAttain

/-!
# Choosing one free real parameter without accidental additive equalities
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace PeriodRange

open scoped Classical
open AngleGrid AngleRay AngleSieve AngleFlat Matrix
variable {n m r q d h N J K L : ℕ} {S T : Finset ℕ} {ι κ : Type}
  {a i j k l : ι} {b : κ} {f g y : ι → ℝ} {w : κ → ℝ} {e : ι ≃ κ}
  {c : ℝ} {t : ℤ}

def mix (f g : ι → ℝ) (x : ℝ) (i : ι) := f i + x * g i

def good (f g : ι → ℝ) (x : ℝ) := ∀ i j k l (t : ℤ), |t|≤2 →
  mix f g x i+mix f g x j=mix f g x k+mix f g x l+t →
    f i+f j=f k+f l+t ∧ g i+g j=g k+g l

def forbidden (f g : ι → ℝ) (p : ι × ι × ι × ι × ℤ) : ℝ :=
  let (i,j,k,l,t) := p
  (f k+f l+t-f i-f j)/(g i+g j-g k-g l)

theorem choose_mix [Fintype ι] (f g : ι → ℝ) {ε : ℝ} (he : 0<ε) :
    ∃ x∈Set.Ioo 0 ε,good f g x := by
  let S : Finset (ι × ι × ι × ι × ℤ) := univ ×ˢ (univ ×ˢ (univ ×ˢ (univ ×ˢ Icc (-2:ℤ) 2)))
  obtain ⟨x,hx,hs⟩ := (Set.Ioo_infinite he).exists_notMem_finset (S.image (forbidden f g))
  refine ⟨x,hx,?_⟩
  intro i j k l t ht h
  unfold mix at h
  have hg : g i+g j=g k+g l := by
    by_contra hn
    apply hs
    refine mem_image.mpr ⟨(i,j,k,l,t),by simp [S,abs_le.mp ht],?_⟩
    have hd : g i+g j-g k-g l≠0 := by intro hh;apply hn;linarith
    change (f k+f l+t-f i-f j)/(g i+g j-g k-g l)=x
    rw [div_eq_iff hd]
    linarith
  exact ⟨by linarith [congrArg (fun v => x*v) hg],hg⟩

theorem good.inj (h : good f g c) (hi : ∀ i j, f i=f j → g i=g j → i=j) :
    Function.Injective (mix f g c) := by
  intro i j he
  obtain ⟨h₁,h₂⟩ := h i j j j 0 (by decide) (by rw [he];simp)
  exact hi i j (by push_cast at h₁;linarith) (by linarith)

end PeriodRange

end Directions
