/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoGeom

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

theorem GP.quotient {q : ℝ} (ha : GP A q) (hb : GP B q) (hq : q≠0)
    (he : A.Nonempty) : (ratios A B).card+1≤A.card+B.card := by
  obtain ⟨x,_,hx⟩ := ha
  obtain ⟨y,hy',hy⟩ := hb
  let S := (range (A.card+B.card-1)).image (fun i => q^i*x/(q^(B.card-1)*y))
  have hs : ratios A B ⊆ S := by
    intro t ht
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_ratios.mp ht
    rw [hx] at ha
    rw [hy] at hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have := mem_range.mp hi
    have := mem_range.mp hj
    refine mem_image.mpr ⟨i+(B.card-1-j),mem_range.mpr (by omega),?_⟩
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hq) hy') (mul_ne_zero (pow_ne_zero _ hq) hy')]
    calc
      _ = q^(i+(B.card-1-j)+j)*x*y := by rw [pow_add];ring
      _ = _ := by rw [show i+(B.card-1-j)+j=i+(B.card-1) by omega,pow_add];ring
  have hc : S.card≤A.card+B.card-1 := card_image_le.trans (card_range _).le
  have := card_le_card hs
  have := card_pos.mpr he
  omega

theorem gp_of_geometric {q : ℝ} (h : Geometric A q) (he : A.Nonempty) : GP A q := by
  have hv (i : ℕ) (hi : i<A.card) : value A i=q^i*value A 0 :=
    by simpa only [zero_add] using h.jump (i:=0) (n:=i) (by omega)
  refine ⟨_,(h.pos _ (value_mem (card_pos.mpr he))).ne',?_⟩
  ext x
  constructor
  · intro hx
    exact mem_image.mpr ⟨_,mem_range.mpr (idx_lt hx),(hv _ (idx_lt hx)).symm.trans (idx_value hx)⟩
  intro hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [←hv _ (mem_range.mp hi)]
  exact value_mem (mem_range.mp hi)

theorem mag_ratios (A B : Finset ℝ) :
    magnitudes (ratios A B)=ratios (magnitudes A) (magnitudes B) := by
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨_,ha,_,hb,rfl⟩ := mem_ratios.mp ht
    exact mem_ratios.mpr ⟨_,mag ha,_,mag hb,(abs_div ..).symm⟩
  intro hx
  obtain ⟨_,ha,_,hb,rfl⟩ := mem_ratios.mp hx
  obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hb
  rw [←abs_div]
  exact mag (mem_ratios.mpr ⟨a,ha',b,hb',rfl⟩)

def progressive (A B : Finset ℝ) : Prop :=
  A.card=1 ∨ B.card=1 ∨ ∃ q, Geometric A q ∧ Geometric B q

theorem progressive.small (h : progressive A B) (he : A.Nonempty) :
    (ratios A B).card+1 ≤ A.card+B.card := by
  rcases h with h|h|⟨q,h₁,h₂⟩
  · have hc : (ratios A B).card≤A.card*B.card := card_image_le.trans (card_product _ _).le
    rw [h,one_mul] at hc
    omega
  · have hc : (ratios A B).card≤A.card*B.card := card_image_le.trans (card_product _ _).le
    rw [h,mul_one] at hc
    omega
  rcases B.eq_empty_or_nonempty with rfl|hb
  · have := card_pos.mpr he
    simp [ratios]
    omega
  exact (gp_of_geometric h₁ he).quotient (gp_of_geometric h₂ hb)
    (zero_lt_one.trans h₁.grow).ne' he

def axialForm (A B : Finset ℝ) (k : ℕ) : Prop :=
  (k=1 ∧ ¬paired A ∧ ¬paired B ∧ ∃ q, 1 < |q| ∧ GP A q ∧ GP B q) ∨
  (paired A ∧ paired B ∧ gap A+gap B=k ∧ progressive (magnitudes A) (magnitudes B))

theorem Proper.classify (h : Proper A B) (hk : k≤1) (he : Even (A.card+B.card+k)) :
    quota A B k ↔ axialForm A B k := by
  constructor
  · intro hd
    rcases h.alternatives hk he hd with ⟨rfl,ha,hb⟩|⟨ha,hb,hg⟩
    · exact Or.inl ⟨rfl,ha,hb,h.signed_gp ha hb hd he⟩
    exact Or.inr ⟨ha,hb,hg,h.mag_geometric hk he hd⟩
  rintro (⟨rfl,_,_,q,hq,h₁,h₂⟩|⟨_,_,hg,hh⟩)
  · have hh := h₁.quotient h₂ (abs_pos.mp (zero_lt_one.trans hq)) h.nonempty
    unfold quota
    omega
  have hu := hh.small (mag_nonempty h.nonempty)
  rw [←mag_ratios] at hu
  have hh' := h.ratios_nz.mag_count
  have := h.nz.mag_count
  have := h.nz'.mag_count
  unfold quota
  omega


end TwoLine


end Directions.Critical
