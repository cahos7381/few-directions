module

public import Directions.NearMinimum.RateRowsHole

/-!
# The exceptional count two n minus six
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Rates

open scoped Classical Pointwise
open Board
variable {G : Type*} [CommGroup G] [DecidableEq G] {p q s g k n m d r t K B : ℕ}
    {A W X V H Y U R F M N : Finset G} {a b x y z u v w : G}
variable {X W H V C Y A Z : Finset ℂˣ} {a b c x y u v z : ℂˣ} {h l j i D : ℕ}

theorem clipped_lift (hs : 4≤s) (hh : h+1=2*s) :
    ∃ X : Finset ℂˣ, X.card=4*s ∧ (∀ x∈coords X, ‖x‖=1) ∧
      ∃ K, Table X 1 K ∧ K+6=2*(4*s) ∧ (codes (coords X)).card=4*h := by
  have hp : 0<h := by omega
  have h₄ : 0<4 := by decide
  obtain ⟨Y,hy,hc,h₀,hu,he⟩ := clipped_example hs hh
  obtain ⟨X,hx,o,hp',hx'⟩ := pull h₄ hp hy
  rw [hc] at hx'
  have hh' := cyc_card h₄
  have hx₀ : X.Nonempty := card_pos.mp (by omega)
  have hq : (pool (cyc 4)).Nonempty := card_pos.mp (by
    rw [pool_size o.group,hh'];decide)
  obtain ⟨e,he'⟩ := hq
  have f := pool_shape hx₀ o.group o.acts he'
  have hY : powerSet X (cyc 4).card=Y := by rwa [hh']
  have hT := four_cost o f hh' hp (by rwa [hY]) (by rwa [hY]) (by rwa [hY]) (by rwa [hY])
  have ha := cyc_unit (Nat.mul_pos h₄ hp) hx
  refine ⟨X,hx',ha,_,single_table hx₀ o.acts he' rfl,by omega,?_⟩
  have hb : Y*Y=cyc h := by
    apply Subset.antisymm ((mul_subset_mul hy hy).trans (cyc_group hp).mul_self.subset)
    intro t ht
    by_cases hn : t=1
    · rw [hn]
      simpa using mul_mem_mul h₀ h₀
    exact restricted_subset _ (he (mem_erase.mpr ⟨hn,ht⟩))
  have hg : 3≤(cyc 4).card := by omega
  rw [card_codes_units ha,full_for_restricted square_bound_units o hg,o.full_count,hY,hb,
    cyc_card hp,hh',mul_comm]

theorem realize_exception (hn : 49≤n) (hr : exceptionalCost n d K) :
    ∃ X : Finset ℂˣ, X.card=n ∧ (∀ x∈coords X, ‖x‖=1) ∧ Table X d K := by
  obtain ⟨rfl,⟨s,rfl⟩,he⟩ := hr
  obtain ⟨X,hx,hu,K',ht,hq,_⟩ := clipped_lift (by omega : 4≤s) (by omega : 2*s-1+1=2*s)
  exact ⟨X,hx,hu,(show K'=K by omega) ▸ ht⟩

theorem table_recorded (hx : X.Nonempty) (hu : ∀ x∈coords X, ‖x‖=1) (ht : Table X d K) :
    exactCost (coords X) (d*X.card) K := by
  have hg : LinearBound.Standard (fun z => ‖z‖=1) := Or.inl rfl
  have he : points (Duo.circle hu)=X := by
    have hh := circle_coords hu
    apply Subset.antisymm
    · exact fun _ h => mem_coords.mp (hh.subset (mem_coords.mpr h))
    exact fun _ h => mem_coords.mp (hh.symm.subset (mem_coords.mpr h))
  have hp := card_pos.mpr hx
  rw [←he] at ht
  have h' := from_table _ (hg.general hu) (by rwa [card_coords]) ht
  rwa [card_coords] at h'

end CompleteViews.Rates

end Directions
