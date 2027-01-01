/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoRatio

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

def chain (x q : ℝ) (n : ℕ) := (range n).image (fun i => q^i*x)

def GP (A : Finset ℝ) (q : ℝ) : Prop := ∃ x, x≠0 ∧ A=chain x q A.card

def sorted (A : Finset ℝ) (i : ℕ) : ℝ :=
  if h : i<(magnitudes A).card then (mem_image.mp (value_mem h)).choose else 0

private theorem sorted_spec (hi : i < (magnitudes A).card) :
    sorted A i∈A ∧ |sorted A i|=value (magnitudes A) i := by
  rw [sorted,dite_eq_left hi]
  exact (mem_image.mp (value_mem hi)).choose_spec

private theorem chain_from_steps {q : ℝ} (h : NZ A) (ha : 2≤A.card) (hp : ¬paired A)
    (hs : ∀ i, i+1<(magnitudes A).card → sorted A (i+1)=q*sorted A i) : GP A q := by
  have hm := mag_single hp
  have hv (i : ℕ) (hi : i<(magnitudes A).card) : sorted A i=q^i*sorted A 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [hs _ hi,ih (by omega),pow_succ];ring
  refine ⟨_,h.ne (sorted_spec (show 0<(magnitudes A).card by omega)).1,?_⟩
  ext t
  constructor
  · intro ht
    have hi := idx_lt (mag ht)
    have hh := sorted_spec hi
    rw [idx_value (mag ht)] at hh
    refine mem_image.mpr ⟨_,mem_range.mpr (hi.trans_eq hm),?_⟩
    rw [←hv _ hi]
    rcases abs_eq_abs.mp hh.2 with h|h
    · exact h
    exact (hp ⟨_,ht,h ▸ hh.1⟩).elim
  intro ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have hu := (mem_range.mp hi).trans_eq hm.symm
  rw [←hv _ hu]
  exact (sorted_spec hu).1

theorem Proper.signed_gp (h : Proper A B) (ha : ¬paired A) (hb : ¬paired B)
    (hd : quota A B 1) (he : Even (A.card+B.card+1)) :
    ∃ q : ℝ, 1 < |q| ∧ GP A q ∧ GP B q := by
  let X := magnitudes A
  let Y := magnitudes B
  have hs := h.saturated le_rfl he hd
  have hm := mag_single ha
  have hn := mag_single hb
  have h₂ : 1<X.card := hm.symm ▸ h.num
  have h₃ : 1<Y.card := hn.symm ▸ h.den
  have heq : (magnitudes (ratios A B)).card=(ratios A B).card := by
    have hh := hs.full
    have hl : (magnitudes (ratios A B)).card≤(ratios A B).card := card_image_le
    unfold quota at hd
    omega
  have hinj : Set.InjOn abs (ratios A B : Set ℝ) := card_image_iff.mp heq
  have step (i j : ℕ) (hi : i+1<X.card) (hj : j+1<Y.card) :
      sorted A (i+1)/sorted A i = sorted B (j+1)/sorted B j := by
    have hi' : i<X.card := by omega
    have hj' : j<Y.card := by omega
    obtain ⟨h₁,e₁⟩ := sorted_spec hi
    obtain ⟨h₂,e₂⟩ := sorted_spec hi'
    obtain ⟨h₃,e₃⟩ := sorted_spec hj
    obtain ⟨h₄,e₄⟩ := sorted_spec hj'
    have hh : sorted A (i+1)/sorted B (j+1) = sorted A i/sorted B j := by
      apply hinj (h.signed.hit _ h₁ _ h₃) (h.signed.hit _ h₂ _ h₄)
      rw [abs_div,abs_div,e₁,e₂,e₃,e₄]
      apply idx_inj (hs.hit _ (value_mem hi) _ (value_mem hj))
        (hs.hit _ (value_mem hi') _ (value_mem hj'))
      have := hs.rank' hi hj
      have := hs.rank' hi' hj'
      omega
    rw [div_eq_div_iff (h.nz'.ne h₃) (h.nz'.ne h₄)] at hh
    rw [div_eq_div_iff (h.nz.ne h₂) (h.nz'.ne h₄)]
    exact hh.trans (mul_comm ..)
  let q := sorted A 1/sorted A 0
  have h₀ : 0<X.card := by omega
  have hq : 1 < |q| := by
    unfold q
    rw [abs_div,(sorted_spec h₂).2,(sorted_spec h₀).2,
      one_lt_div (h.nz.positive _ (value_mem h₀))]
    exact value_lt (by decide) h₂
  refine ⟨q,hq,chain_from_steps h.nz h.num ha ?_,chain_from_steps h.nz' h.den hb ?_⟩
  · intro i hi
    have hi' : i<(magnitudes A).card := by omega
    exact (div_eq_iff (h.nz.ne (sorted_spec hi').1)).mp ((step i 0 hi h₃).trans
      (step 0 0 h₂ h₃).symm)
  intro j hj
  have hj' : j<(magnitudes B).card := by omega
  exact (div_eq_iff (h.nz'.ne (sorted_spec hj').1)).mp (step 0 j h₂ hj).symm


end TwoLine


end Directions.Critical
