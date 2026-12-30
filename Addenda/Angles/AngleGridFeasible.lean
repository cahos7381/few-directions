module

public import Addenda.Angles.AngleGridRank

/-!
# Maximal active sets of a feasible finite linear system
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleGrid

open scoped Classical
open Matrix
variable {n m k h r : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {u v w : Fin n → ℤ} {s t : Finset (Fin n)}
variable {ι : Type} {R : ι → Fin n → ℝ} {b : ι → ℝ} {B : Finset ι}
    {x y d : Fin n → ℝ}

def satisfies (B : Finset ι) (R : ι → Fin n → ℝ) (b : ι → ℝ) (x : Fin n → ℝ) :=
  ∀ i∈B,b i≤R i ⬝ᵥ x

def tight (B : Finset ι) (R : ι → Fin n → ℝ) (b : ι → ℝ) (x : Fin n → ℝ) :=
  B.filter fun i => R i ⬝ᵥ x=b i

theorem maximal_tight (hx : satisfies B R b x) :
    ∃ y, satisfies B R b y ∧
      ∀ z,satisfies B R b z → (tight B R b z).card≤(tight B R b y).card := by
  let C := B.powerset.filter fun T => ∃ y,satisfies B R b y ∧ tight B R b y=T
  have h (z) (hz : satisfies B R b z) : tight B R b z∈C :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),z,hz,rfl⟩
  obtain ⟨T,hT,hm⟩ := C.exists_max_image Finset.card ⟨_,h x hx⟩
  obtain ⟨-,y,hy,rfl⟩ := mem_filter.mp hT
  exact ⟨y,hy,fun z hz => hm _ (h z hz)⟩

theorem direction (hd : detects B R) (hv : ¬detects (tight B R b x) R) :
    ∃ d, (∀ i∈tight B R b x,R i ⬝ᵥ d=0) ∧ ∃ i∈B,0<R i ⬝ᵥ d := by
  unfold detects at hv
  push Not at hv
  obtain ⟨v,hv,he⟩ := hv
  obtain ⟨j,hj,hh⟩ := hd v hv
  rcases hh.lt_or_gt with hl|hl
  · exact ⟨-v,fun i hi => by rw [dotProduct_neg,he _ hi,neg_zero],j,hj,
      by rw [dotProduct_neg];linarith⟩
  exact ⟨v,he,j,hj,hl⟩

theorem enlarge (hx : satisfies B R b x)
    (h₀ : ∀ i∈tight B R b x,R i ⬝ᵥ d=0) (h₁ : ∃ i∈B,0<R i ⬝ᵥ d) :
    ∃ y,satisfies B R b y ∧ tight B R b x ⊂ tight B R b y := by
  let V := B.filter fun i => 0 < R i ⬝ᵥ d
  let f (i : ι) := (R i ⬝ᵥ x-b i) / (R i ⬝ᵥ d)
  obtain ⟨k,hk,hkd⟩ := h₁
  obtain ⟨j,hj,hm⟩ := V.exists_min_image f ⟨_,mem_filter.mpr ⟨hk,hkd⟩⟩
  obtain ⟨hj,hjd⟩ := mem_filter.mp hj
  have hp : 0≤f j := div_nonneg (sub_nonneg.mpr (hx _ hj)) hjd.le
  let y := x-f j • d
  have he (i) : R i ⬝ᵥ y=R i ⬝ᵥ x-f j*(R i ⬝ᵥ d) := by
    rw [show y=x-f j • d from rfl,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  refine ⟨y,?_,?_,?_⟩
  · intro i hi
    rw [he]
    by_cases hv : 0 < R i ⬝ᵥ d
    · have h := hm i (mem_filter.mpr ⟨hi,hv⟩)
      have h' : f j*(R i ⬝ᵥ d)≤R i ⬝ᵥ x-b i := (le_div_iff₀ hv).mp h
      linarith
    have := mul_nonpos_of_nonneg_of_nonpos hp (le_of_not_gt hv)
    linarith [hx _ hi]
  · intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,by
      rw [he,h₀ _ hi,mul_zero,sub_zero];exact (mem_filter.mp hi).2⟩
  intro hs
  have ht : j∈tight B R b y := mem_filter.mpr ⟨hj,by
    rw [he,show f j=(R j ⬝ᵥ x-b j)/(R j ⬝ᵥ d) from rfl,div_mul_cancel₀ _ hjd.ne'];ring⟩
  exact hjd.ne' (h₀ j (hs ht))

theorem vertex (hd : detects B R) (hx : satisfies B R b x) :
    ∃ y, satisfies B R b y ∧ ∃ f : Fin n → ι, (∀ i,f i∈B) ∧
      (Matrix.of (fun i => R (f i))).det≠0 ∧ ∀ i,R (f i) ⬝ᵥ y=b (f i) := by
  obtain ⟨y,hy,hm⟩ := maximal_tight hx
  have hh : detects (tight B R b y) R := by
    by_contra hv
    obtain ⟨d,hd₀,hd₁⟩ := direction hd hv
    obtain ⟨z,hz,hs⟩ := enlarge hy hd₀ hd₁
    exact (card_lt_card hs).not_ge (hm z hz)
  obtain ⟨f,hf,ht⟩ := select hh
  exact ⟨y,hy,f,fun i => (mem_filter.mp (hf i)).1,ht,fun i => (mem_filter.mp (hf i)).2⟩

end AngleGrid

end Directions
