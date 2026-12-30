/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuTwelvePanel

/-!
# Restricting a maximal torsion graph to an order divisible by thirty
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
open _root_.Directions.Torsion
open scoped ComplexConjugate

namespace TwelvePanel

variable {w x y : ℂ} {h : ℕ}

def active (h : ℕ) := table.filter fun t => 60∣t.1*h ∧ 60∣t.2*h

theorem root_iff (hw : IsPrimitiveRoot w 60) (hh : 0<h) (n : ℕ) :
    w^n∈roots h ↔ 60∣n*h := by
  rw [mem_roots hh,←pow_mul,hw.pow_eq_one_iff_dvd]

theorem pairs (hw : IsPrimitiveRoot w 60) (hh : 0<h) :
    (x∈roots h ∧ y∈roots h ∧ (exampleMap w).Holds x y) ↔
      ∃ i∈active h, x=left w i ∧ y=right w i := by
  constructor
  · rintro ⟨hx,hy,he⟩
    have ht := dom_subset (exampleMap w) hh
      (show x∈dom (exampleMap w) h from mem_filter.mpr ⟨hx,y,hy,he⟩)
    rw [full hw,mem_coe] at ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have hq := (proper hw).unique he (holds hw i hi)
    subst y
    exact ⟨i,mem_filter.mpr ⟨hi,(root_iff hw hh _).mp hx,(root_iff hw hh _).mp hy⟩,rfl,rfl⟩
  rintro ⟨i,hi,rfl,rfl⟩
  obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
  exact ⟨(root_iff hw hh _).mpr h₁,(root_iff hw hh _).mpr h₂,holds hw i hi⟩

theorem domain (hw : IsPrimitiveRoot w 60) (hh : 0<h) :
    dom (exampleMap w) h = (active h).image (left w) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,y,hy,he⟩ := mem_filter.mp hz
    obtain ⟨t,ht,rfl,_⟩ := (pairs hw hh).mp ⟨hz,hy,he⟩
    exact mem_image_of_mem _ ht
  intro hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hy,he⟩ := (pairs hw hh).mpr ⟨i,hi,rfl,rfl⟩
  exact mem_filter.mpr ⟨hx,_,hy,he⟩

theorem opposite_domain (hw : IsPrimitiveRoot w 60) (hh : 0<h) :
    dom (swap (exampleMap w)) h = (active h).image (right w) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,y,hy,he⟩ := mem_filter.mp hz
    obtain ⟨t,ht,_,rfl⟩ := (pairs hw hh).mp ⟨hy,hz,swap_iff.mp he⟩
    exact mem_image_of_mem _ ht
  intro hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hy,he⟩ := (pairs hw hh).mpr ⟨i,hi,rfl,rfl⟩
  exact mem_filter.mpr ⟨hy,_,hx,swap_iff.mpr he⟩

theorem active_eq (hd : 30∣h) : active h=if 60∣h then table else panel := by
  split
  · rename_i hh
    exact filter_eq_self.mpr fun i _ =>
      ⟨dvd_mul_of_dvd_right hh i.1,dvd_mul_of_dvd_right hh i.2⟩
  rename_i hh
  have hs : ∀ i∈panel, 2∣i.1 ∧ 2∣i.2 := by decide
  have hd' (n : ℕ) (hn : 2∣n) : 60∣n*h := Nat.mul_dvd_mul hn hd
  apply Subset.antisymm
  · intro i hi
    obtain ⟨hi,ha,_⟩ := mem_filter.mp hi
    rcases mem_insert.mp hi with rfl|hi
    · exact (hh ((by decide : Nat.Coprime 60 23).dvd_of_dvd_mul_left ha)).elim
    rcases mem_insert.mp hi with rfl|hi
    · exact (hh ((by decide : Nat.Coprime 60 53).dvd_of_dvd_mul_left ha)).elim
    exact hi
  intro i hi
  exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hi),
    hd' _ (hs i hi).1,hd' _ (hs i hi).2⟩

theorem count (hw : IsPrimitiveRoot w 60) (hh : 0<h) (hd : 30∣h) :
    (dom (exampleMap w) h).card=if 60∣h then 14 else 12 := by
  have hs : active h⊆table := filter_subset _ _
  rw [domain hw hh,card_image_of_injOn ((distinct hw).1.mono (coe_subset.mpr hs)),active_eq hd]
  split <;> decide

theorem neg_index (hw : IsPrimitiveRoot w 60) {i j : ℕ} (e : w^i = -(w^j)) :
    i%60=(j+30)%60 := by
  have hp (n : ℕ) : w^(n%60)=w^n := by rw [hw.eq_orderOf]; exact pow_mod_orderOf _ _
  apply hw.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [hp,hp,pow_add,phase_half hw,mul_neg_one,e]

theorem free (hw : IsPrimitiveRoot w 60) (hh : 0<h) (hd : 30∣h) (he : ¬60∣h) :
    (∀ x∈dom (exampleMap w) h, -x∉dom (exampleMap w) h) ∧
    (∀ y∈dom (swap (exampleMap w)) h, -y∉dom (swap (exampleMap w)) h) := by
  have hz : ∀ i∈panel, ∀ j∈panel,
      i.1%60 ≠ (j.1+30)%60 ∧ i.2%60 ≠ (j.2+30)%60 := by decide
  rw [domain hw hh,opposite_domain hw hh,active_eq hd,ite_eq_right he]
  constructor
  · intro x hx hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,e⟩ := mem_image.mp hy
    exact (hz i hi j hj).1 (neg_index hw e)
  intro y hy hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨i,hi,e⟩ := mem_image.mp hx
  exact (hz i hi j hj).2 (neg_index hw e)

theorem example_twelve :
    ∃ F : Form, F.Proper ∧ F.Mixed ∧ (dom F 30).card=12 ∧
      (∀ x∈dom F 30, -x∉dom F 30) ∧ (∀ y∈dom (swap F) 30, -y∉dom (swap F) 30) ∧
      (dom F 60).card=14 := by
  have hw := Complex.isPrimitiveRoot_exp 60 (by decide)
  have hf := free hw (by decide : 0<30) (by decide) (by decide)
  exact ⟨_,proper hw,mixed hw,count hw (by decide : 0<30) (by decide),hf.1,hf.2,
    count hw (by decide : 0<60) (by decide)⟩

end TwelvePanel
end Fu

end Directions.BandGap.Lift
