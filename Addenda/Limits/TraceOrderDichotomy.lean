module

public import Addenda.Limits.TraceOrderCatalog

/-!
# Unbounded exact orders, no finite host and continuum many classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Frequency

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
  {n m i j k l h N J M : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {R : Finset ℂ → Prop} {ι : Type} {a : ι} {f : ι → ℝ}
variable {B : Set ℕ} {d e b r : ℕ}
open Cardinal

def seen (n : ℕ) (B : Set ℕ) :=
  ∃ N∈B,tinyCost n<N ∧ N≤escapeBound n (tinyCost n)

theorem wide.hits (hw : wide n R) (hr : stable R) (hn : 5≤n) (b : ℕ) :
    ∃ K∈orders n R,b<K ∧ K≤escapeBound n b := by
  obtain ⟨P,⟨rfl,he,hx,hp⟩,hh⟩ := hw
  obtain ⟨F,hu,ho⟩ := normalize he (by omega)
  have hc := card_image_of_injective P F.injective
  have hm : mobile (anchor ho) (angles (P.image F)) := by
    by_contra ha
    obtain ⟨M,hM,hb,hf⟩ := small_roots hu ho ha
    rw [hc] at hb
    exact hh ⟨M,hM,hb,F,hf⟩
  obtain ⟨K,hk,hl,hb⟩ := bounded_escape (Ranging.normal ho) hm b
  rw [Fintype.card_coe,hc] at hb
  exact ⟨K,into_orders hr hp ⟨he.general,hx⟩ hn hu ho hk,hl,hb⟩

theorem wide_of_order (ht : N∈orders n R) (hl : tinyCost n<N) : wide n R := by
  obtain ⟨P,rfl,he,hx,hp,hN⟩ := ht
  refine ⟨P,⟨rfl,he,hx,hp⟩,?_⟩
  rintro ⟨M,hM,hb,hf⟩
  exact hl.not_ge ((Nat.le_of_dvd hM ((hN.2 M hM).mp hf)).trans hb)

theorem wide_iff (hr : stable R) (hn : 5≤n) : wide n R ↔ seen n (orders n R) := by
  refine ⟨fun hw => hw.hits hr hn _,?_⟩
  rintro ⟨N,hN,hl,_⟩
  exact wide_of_order hN hl

theorem infinite_orders (hr : stable R) (hn : 5≤n) :
    (orders n R).Infinite ↔ wide n R := by
  constructor
  · intro h
    obtain ⟨N,hN,hl⟩ := h.exists_gt (tinyCost n)
    exact wide_of_order hN hl
  intro h
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  obtain ⟨K,hk,hl,_⟩ := h.hits hr hn b
  exact ⟨K,hk,hl⟩

theorem infinite_catalog (hr : stable R) (hn : 5≤n) :
    (catalog n R).Infinite ↔ wide n R := by
  constructor
  · intro h
    by_contra he
    exact h (catalog_finite he)
  intro hw
  apply Set.infinite_coe_iff.mp
  exact aleph0_le_mk_iff.mp ((hw.size hr hn).2.symm ▸ aleph0_lt_continuum.le)

theorem has_free (hr : stable R) (hn : 5≤n) :
    (freeCatalog n R).Nonempty ↔ wide n R := by
  constructor
  · rintro ⟨_,P,hp,he,_⟩
    exact ⟨P,hp,fun ⟨N,hN,_,hh⟩ => he N hN hh⟩
  intro hw
  have ht : Infinite (freeCatalog n R) :=
    aleph0_le_mk_iff.mp ((hw.size hr hn).1.symm ▸ aleph0_lt_continuum.le)
  exact (Set.infinite_coe_iff.mp ht).nonempty

end Turn.Frequency

end Directions
