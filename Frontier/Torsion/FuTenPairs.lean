/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTenThirty

/-!
# All ten torsion matches at the order-thirty radius
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate
namespace Panel
open Six
namespace Ten

variable {z : ℂ} {h : ℕ}

def table : Finset (ℕ×ℕ) :=
  {(0,5),(5,0),(1,3),(3,1),(14,28),(28,14),(19,27),(27,19),(22,26),(26,22)}

def exponents (z : ℂ) := table.image (fun i => z^i.1)

theorem table_holds (hz : IsPrimitiveRoot z 30) (i : ℕ×ℕ) (hi : i∈table) :
    (chord (apex z)).Holds (z^i.1) (z^i.2) := by
  have hH := half_thirty hz
  have hP := cyclo_thirty hz
  have h0 : (chord (apex z)).Holds (z^0) (z^5) := by
    rw [chord,ray_iff,apex_conj hz,apex,mirrorApex]
    linear_combination (-z^4+z^3-z^2+z)*hP
  have h1 : (chord (apex z)).Holds (z^1) (z^3) := by
    rw [chord,ray_iff,apex_conj hz,apex,mirrorApex]
    linear_combination (-z^3+z^2-z+1)*hP
  have h2 : (chord (apex z)).Holds (z^14) (z^28) := by
    rw [chord,ray_iff,apex_conj hz,apex,mirrorApex]
    linear_combination (-z^34+z^31+z^30+z^29-z^28+z^19-z^16-z^15-z^14-z^4+z+1)*hH
  have h3 : (chord (apex z)).Holds (z^19) (z^27) := by
    rw [chord,ray_iff,apex_conj hz,apex,mirrorApex]
    linear_combination (-z^38+z^35+z^34+z^33-z^32+z^23-z^20-z^19-z^18+z^17-z^12-z^8+z^5+z^3-z^2)*hH+(z^4-z^3+z^2+1)*hP
  have h4 : (chord (apex z)).Holds (z^22) (z^26) := by
    rw [chord,ray_iff,apex_conj hz,apex,mirrorApex]
    linear_combination (-z^40+z^37+z^36+z^35-z^34+z^25-z^22-z^21-z^20+z^19-z^11-z^10+z^6+z^5-z^4)*hH+(z^3+1)*hP
  simp only [table,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact ray_symm h0
  · exact h1
  · exact ray_symm h1
  · exact h2
  · exact ray_symm h2
  · exact h3
  · exact ray_symm h3
  · exact h4
  · exact ray_symm h4

theorem ten_distinct (hz : IsPrimitiveRoot z 30) : (exponents z).card=10 := by
  have h₁ : ∀ i∈table,i.1<30 := by decide
  have h₂ : ∀ i∈table,∀ j∈table,i.1=j.1 → i=j := by decide
  have he : Set.InjOn (fun i : ℕ×ℕ => z^i.1) ↑table :=
    fun i hi j hj eq => h₂ i hi j hj (hz.pow_inj (h₁ i hi) (h₁ j hj) eq)
  rw [exponents,card_image_of_injOn he]
  decide

theorem model_subset (hz : IsPrimitiveRoot z 30) :
    exponents z ⊆ dom (chord (apex z)) 30 := by
  have root (j : ℕ) : z^j∈roots 30 := by
    rw [mem_roots (by decide),←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr ⟨root _,_,root _,table_holds hz i hi⟩

theorem model_complete (hz : IsPrimitiveRoot z 30) (hh : 0<h) (hd : 30∣h) :
    dom (chord (apex z)) h=exponents z := by
  have hr := apex_radius hz
  exact (eq_of_subset_of_card_le ((model_subset hz).trans (domain_lift _ (by decide) hh hd))
    ((hr.axis_free.local_bound hr.proper hr.mixed hh).trans (ten_distinct hz).ge)).symm

theorem all_thirty (hz : IsPrimitiveRoot z 30) :
    torsion (chord (apex z))=↑(exponents z) := by
  have hr := apex_radius hz
  obtain ⟨k,hk,he⟩ := realized_at hr.proper hr.mixed (by decide : 0<30)
  rw [he,model_complete hz (Nat.mul_pos (by decide) hk) (dvd_mul_right _ _)]

theorem thirty (hz : IsPrimitiveRoot z 30) :
    AxisFree (chord (apex z)) ∧ (dom (chord (apex z)) 30).card=10 ∧
    (torsion (chord (apex z))).ncard=10 := by
  rw [all_thirty hz,Set.ncard_coe_finset,model_complete hz (by decide) (dvd_refl _),ten_distinct hz]
  exact ⟨(apex_radius hz).axis_free,rfl,rfl⟩

theorem thirty_dvd (hz : IsPrimitiveRoot z 30) (hh : 0<h)
    (hc : 8<(dom (chord (apex z)) h).card) : 30∣h := by
  by_contra hn
  have hp : (z^19)^h≠1 := fun he => hn ((hz.pow_of_coprime 19 (by decide)).dvd_of_pow_eq_one h he)
  have hq : z^h≠1 := fun he => hn (hz.dvd_of_pow_eq_one h he)
  let U := dom (chord (apex z)) h
  have hs : U⊆exponents z := by
    rw [←coe_subset,←all_thirty hz];exact dom_subset _ hh
  have hi : z∉U := fun he => hq ((mem_roots hh).mp (mem_filter.mp he).1)
  have hj : z^19∉U := fun he => hp ((mem_roots hh).mp (mem_filter.mp he).1)
  have h₀ : z^19≠z := fun he => (by decide : (19:ℕ)≠1)
    (hz.pow_inj (by decide) (by decide) (he.trans (pow_one z).symm))
  have h₁ : z∈exponents z := mem_image.mpr ⟨(1,3),by decide,pow_one _⟩
  have h₂ : z^19∈exponents z := mem_image.mpr ⟨(19,27),by decide,rfl⟩
  have h₃ := card_le_card (insert_subset h₂ (insert_subset h₁ hs))
  rw [card_insert_of_notMem (by simp [hj,h₀]),card_insert_of_notMem hi,ten_distinct hz] at h₃
  unfold U at h₃
  omega

end Ten
end Panel
end Fu

end Directions.BandGap.Lift
