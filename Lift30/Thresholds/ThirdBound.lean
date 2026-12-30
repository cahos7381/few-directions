/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.GramExplicit
/-!
# A common torsion bound and parity of occupied sets
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ}
local notation "φ" => Corona.phase


/-- Uniform bound on angular coincidences modulo torsion. -/
structure Thin (P : Finset ℂ) (h : ℕ) : Prop where
  unit : UnitSet P
  pos : 0<h
  small : h≤6
  parity : Even h
  align : ∀ x∈P, ∀ y∈P, φ x=φ y → x^h=y^h

theorem thin (hu : UnitSet P) (hp : Over K P) (hn : 5≤P.card) (hb : OrderBound K 6) :
    ∃ h, Thin P h := by
  obtain ⟨u,hs⟩ := (real_parts hu hp hn).system hu (by omega)
  let R := ((P ×ˢ P).filter (fun a => φ a.1=φ a.2)).image (fun a => a.1/a.2)
  have hf : ∀ x∈R, Axes K u x ∧ ∃ m : ℕ, 0<m ∧ x^m=1 := by
    intro x hx
    obtain ⟨⟨a,b⟩,hh,rfl⟩ := mem_image.mp hx
    obtain ⟨ht,he⟩ := mem_filter.mp hh
    obtain ⟨ha,hb'⟩ := mem_product.mp ht
    obtain ⟨m,hm,hq⟩ := (phase_eq (hu _ ha) (hu _ hb')).mp he
    exact ⟨hs.ratio _ ha _ hb',m,hm,by
      dsimp only
      rw [div_pow,hq,div_self (pow_ne_zero _ (unit_ne (hu _ hb')))]⟩
  have h₁ : Axes K u (-1) := ⟨by simp,0,K.zero_mem,by simp⟩
  obtain ⟨h,hd,hv,⟨v,hv',hm⟩,hh'⟩ := Tips.joint_period hs.square (by decide : 0<2)
    (IsPrimitiveRoot.neg_one 0 (by decide)) h₁ id hf
  have ht : h≤6 := by
    by_cases hi : 4≤h
    · exact hb _ (adm_of_axes hi hv' hm)
    omega
  refine ⟨h,hu,hv,ht,even_iff_two_dvd.mpr hd,?_⟩
  intro x hx y hy he
  have hi : (x/y)^h=1 := hh' _ (mem_image.mpr ⟨(x,y),mem_filter.mpr
    ⟨mem_product.mpr ⟨hx,hy⟩,he⟩,rfl⟩)
  rwa [div_pow,div_eq_one_iff_eq (pow_ne_zero _ (unit_ne (hu _ hy)))] at hi

theorem Thin.at_point (o : Thin P h) (hx : x∈P) :
    cell P (φ x) ⊆ Directions.layer h x := by
  intro y hy
  obtain ⟨hy,he⟩ := mem_cell.mp hy
  exact (mem_layer o.pos (unit_ne (o.unit _ hx))).mpr (o.align _ hy _ hx he)

theorem Thin.at_cell (o : Thin P h) (hx : x∈cell P α) :
    cell P α ⊆ Directions.layer h x := by
  obtain ⟨hy,rfl⟩ := mem_cell.mp hx
  exact o.at_point hy

theorem Thin.bound (o : Thin P h) (α : ℝ) : (cell P α).card≤6 := by
  rcases (cell P α).eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  have hi := card_le_card (o.at_cell hx)
  rw [card_layer o.pos (unit_ne (o.unit _ (mem_cell.mp hx).1))] at hi
  exact hi.trans o.small

theorem Thin.of_subset (o : Thin P h) (hs : Q⊆P) : Thin Q h :=
  ⟨fun _ hx => o.unit _ (hs hx),o.pos,o.small,o.parity,
   fun _ hx _ hy => o.align _ (hs hx) _ (hs hy)⟩

theorem unit_product (hx : UnitSet X) (hy : UnitSet Y) : UnitSet (X*Y) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
  rw [norm_mul,hx _ ha,hy _ hb,one_mul]

theorem unit_restricted (hp : UnitSet P) : UnitSet (products P) := by
  intro z hz
  obtain ⟨a,ha,b,hb,_,rfl⟩ := (mem_products hp).mp hz
  rw [norm_mul,hp _ ha,hp _ hb,one_mul]

theorem paired_even (hu : UnitSet P) (hs : Symmetric P) : Even P.card := by
  revert hu hs
  refine Finset.strongInductionOn P ?_
  · intro P ih hu hs
    rcases P.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have hi : -x≠x := fun he => unit_ne (hu _ hx) (neg_eq_self.mp he)
    have h₀ : -x∈P.erase x := mem_erase.mpr ⟨hi,hs _ hx⟩
    have he := ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset (-x) _) (erase_ssubset hx))
      (fun _ hy => hu _ (mem_erase.mp (mem_erase.mp hy).2).2) (by
        intro y hy
        obtain ⟨h₁,h₂⟩ := mem_erase.mp hy
        obtain ⟨h₃,hy⟩ := mem_erase.mp h₂
        exact mem_erase.mpr ⟨mt neg_inj.mp h₃,mem_erase.mpr
          ⟨fun he => h₁ (neg_eq_iff_eq_neg.mp he),hs _ hy⟩⟩)
    have := card_erase_add_one h₀
    have := card_erase_add_one hx
    rw [Nat.even_iff] at he ⊢
    omega

theorem paired_product (hs : Symmetric X) : Symmetric (X*Y) := by
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
  rw [←neg_mul]
  exact mul_mem_mul (hs _ ha) hb

end Directions.BandGap.Lift.Drop.Gram.Three
