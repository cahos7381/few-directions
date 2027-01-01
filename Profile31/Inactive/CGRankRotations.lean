/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankAbelian

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Finite multiplier groups and the translations furnished by their commutators. -/

namespace ComplexGap

namespace Rank

variable {S : Finset Chart} {U : Finset ℂ} {q u : ℂ} {g z : Chart}

def Periodic (S : Finset Chart) := ∀ z∈S, ∃ m : ℕ, 0<m ∧ z.1^m=1

def rotations (S : Finset Chart) := Submonoid.closure (↑(S.image Prod.fst) : Set ℂ)

structure Rotations (S : Finset Chart) (U : Finset ℂ) : Prop where
  mem : ∀ u, u∈U ↔ u∈rotations S
  ne : ∀ u∈U, u≠0

theorem exists_rotations (hp : Periodic S) : ∃ U : Finset ℂ, Rotations S U := by
  obtain ⟨V,hv,hn,hc⟩ := Easy.rotations hp
  have hh : ∀ u∈rotations S, ∀ v∈V, u*v∈V := by
    intro u hu
    induction hu using Submonoid.closure_induction with
    | mem u hu =>
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
      exact hc z hz
    | one => simp
    | mul a b _ _ ha hb =>
      intro v hw
      rw [mul_assoc]
      exact ha _ (hb v hw)
  let U := V.filter (fun u => u∈rotations S)
  refine ⟨U,⟨?_,fun _ h => hn _ (mem_filter.mp h).1⟩⟩
  intro u
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  simpa using hh _ h 1 hv

theorem Rotations.one (h : Rotations S U) : 1∈U :=
  (h.mem _).mpr (rotations S).one_mem

theorem Rotations.mul (h : Rotations S U) {v : ℂ} (hu : u∈U) (hv : v∈U) : u*v∈U :=
  (h.mem _).mpr ((rotations S).mul_mem ((h.mem _).mp hu) ((h.mem _).mp hv))

theorem Rotations.gen (h : Rotations S U) (hg : g∈S) : g.1∈U :=
  (h.mem _).mpr (Submonoid.subset_closure (mem_image_of_mem Prod.fst hg))

theorem Rotations.order (h : Rotations S U) (hu : u∈U) : ∃ m : ℕ, 0<m ∧ u^m=1 := by
  have hv (i : ℕ) : u^i∈U := (h.mem _).mpr ((rotations S).pow_mem ((h.mem _).mp hu) _)
  have he : ¬ Function.Injective (fun i : ℕ => u^i) := by
    intro hi
    have hs : (range (U.card+1)).image (fun i => u^i) ⊆ U := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hv i
    have ht := card_le_card hs
    rw [card_image_of_injective _ hi,card_range] at ht
    omega
  unfold Function.Injective at he
  push Not at he
  obtain ⟨i,j,he,hne⟩ := he
  have ht {i j : ℕ} (hij : i<j) (heq : u^i=u^j) : u^(j-i)=1 := by
    apply mul_left_cancel₀ (pow_ne_zero i (h.ne _ hu))
    rw [←pow_add,Nat.add_sub_of_le hij.le,mul_one,heq]
  rcases lt_or_gt_of_ne hne with h'|h'
  · exact ⟨j-i,by omega,ht h' he⟩
  exact ⟨i-j,by omega,ht h' he.symm⟩

theorem Rotations.inverse (h : Rotations S U) (hu : u∈U) : u⁻¹∈U := by
  obtain ⟨m,hm,he⟩ := h.order hu
  have he' : u⁻¹ = u^(m-1) := by
    apply mul_left_cancel₀ (h.ne _ hu)
    rw [mul_inv_cancel₀ (h.ne _ hu),←pow_succ',Nat.sub_add_cancel hm,he]
  rw [he']
  exact (h.mem _).mpr ((rotations S).pow_mem ((h.mem _).mp hu) _)

theorem multiplier_available (h : u∈rotations S) :
    ∃ b : ℂ, Available S (fun x => u*x+b) := by
  induction h using Submonoid.closure_induction with
  | mem u hu =>
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact ⟨z.2,Available.of_mem hz⟩
  | one =>
    refine ⟨0,?_⟩
    simpa [Function.id_def] using Available.id S
  | mul a b _ _ ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    refine ⟨a*y+x,?_⟩
    simpa only [Function.comp_def,mul_add,mul_assoc,add_assoc] using hx.comp hy

def offsets (S : Finset Chart) (g : Chart) (U : Finset ℂ) :=
  (S ×ˢ U).image fun p => bracket g p.1 / p.2

theorem offset_available (h : Rotations S U) (hg : g∈S) (hz : z∈S) (hu : u∈U) :
    Available S (fun x => x + bracket g z / u) := by
  obtain ⟨b,c,hc⟩ := multiplier_available ((h.mem _).mp (h.inverse hu))
  refine ⟨4+2*c,?_⟩
  intro A e he
  have hs : Step A (4*e) (bracket g z) :=
    Step.commutator (h.ne _ (h.gen hz)) (h.ne _ (h.gen hg)) (he _ hg) (he _ hz)
  have ha : Action A (c*e) u⁻¹ := ⟨b,inv_ne_zero (h.ne _ hu),hc A e he⟩
  rw [div_eq_mul_inv,mul_comm _ u⁻¹,add_mul,mul_assoc 2]
  exact ha.scale hs

end Rank

end ComplexGap

end Directions.Critical
