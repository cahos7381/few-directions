/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Types.TypePowers

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace GrowthTypes

/-! A common root extraction turns a finite list of multiplicative
relations into Laurent presentations with the same number of generators. -/

open Real
variable {d k n : ℕ} {q : Fin d → ℂ} {u : ℂ} {T : Finset Point} {p z : Point}

theorem common_power {V : Finset ℂ} (h : ∀ x∈V, Tied q x) :
    ∃ n : ℕ, 0<n ∧ ∀ x∈V, ∃ b : Fin d → ℤ, x^n = ∏ i, q i ^ b i := by
  induction V using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert x V hx ih =>
    obtain ⟨m,hm,b,hb⟩ := h _ (mem_insert_self x V)
    obtain ⟨n,hn,hh⟩ := ih fun y hy => h _ (mem_insert_of_mem hy)
    refine ⟨m*n,by positivity,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact extend hb (dvd_mul_right m n)
    obtain ⟨c,hc⟩ := hh y hy
    exact extend hc (dvd_mul_left n m)

theorem present {g : Fin d → ℂ} (hn : 0<n) (hg : ∀ i, g i≠0)
    (hr : ∀ i, (g i)^n=q i) {b : Fin d → ℤ} (hu : u^n = ∏ i, q i ^ b i) :
    Laurent g u := by
  let y := ∏ i, g i ^ b i
  have hy : y≠0 := prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hg i)
  have he : y^n = u^n := by
    unfold y
    rw [←prod_pow,hu]
    apply prod_congr rfl
    intro i _
    rw [←hr,←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_mul,mul_comm]
  exact ⟨u/y,b,⟨n,hn,by rw [div_pow,←he,div_self (pow_ne_zero _ hy)]⟩,
    (div_mul_cancel₀ _ hy).symm⟩

theorem generators {V : Finset ℂ} (hq : ∀ i, q i≠0) (h : ∀ x∈V, Tied q x) :
    ∃ g : Fin d → ℂ, (∀ i, g i≠0) ∧ ∀ x∈V, Laurent g x := by
  obtain ⟨n,hn,hh⟩ := common_power h
  choose g hr using fun i => IsAlgClosed.exists_pow_nat_eq (q i) hn
  have hg : ∀ i, g i≠0 := by
    intro i hi
    exact hq i ((hr i).symm.trans (by rw [hi,zero_pow hn.ne']))
  refine ⟨g,hg,?_⟩
  intro x hx
  obtain ⟨b,hb⟩ := hh x hx
  exact present hn hg hr hb

end GrowthTypes

end ComplexGap

end Directions.Critical
