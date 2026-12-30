module

public import Lift30.Background.Structure.StableUpper
public import Directions.NearMinimum.LinearModel

/-!
# Generic exceptional pairs over an arbitrary punctured polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Trim

variable {P A : Finset ℂ} {p : ℂ} {h k : ℕ}

theorem both_symm (P : Finset ℂ) : SymmetricAtZero (both P) :=
  fun x hx => (symmetric P x).mpr hx

theorem both_pair (p : ℂ) (P : Finset ℂ) :
    both (insert (-p) (insert p P)) = insert (-p) (insert p (both P)) := by
  ext x
  simp only [mem_both,mem_insert,neg_eq_iff_eq_neg,neg_neg]
  tauto

theorem pair_fans (hf : Fresh (insert 0 (both P)) p) :
    codes (insert (-p) (insert p P)) = codes P ∪ (insert 0 (both P)).image (fan p) := by
  obtain ⟨hp,hn,hn'⟩ := pair_notMem (both_symm _) hf
  have hs : P ⊆ both P := subset_union_left
  rw [codes_insert (show -p ∉ insert p P from fun h => hn' (insert_subset_insert _ hs h)),
    codes_insert (show p ∉ P from fun h => hn (hs h)),image_insert,image_insert,opposite_axis hp]
  have h : (negs P).image (fan p) = P.image (fan (-p)) := by
    simp only [negs,image_image,Function.comp_def,Filling.neg_fan]
  rw [both,image_union,h]
  ext d
  simp only [mem_union,mem_insert]
  tauto

theorem add_pair_exact (hz : 0 ∉ both P) (hf : Fresh (insert 0 (both P)) p) :
    (codes (insert (-p) (insert p P))).card = (codes P).card + (both P).card + 1 := by
  have hd : Disjoint (codes P) ((insert 0 (both P)).image (fan p)) := by
    apply disjoint_left.mpr
    intro d hd he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    have hs : P ⊆ both P := subset_union_left
    exact hf.2 x hx (codes_mono (hs.trans (subset_insert ..)) hd)
  rw [pair_fans hf,card_union_of_disjoint hd,card_image_of_injOn hf.inj,card_insert_of_notMem hz,
    add_assoc]

structure Grown (P A : Finset ℂ) (k : ℕ) : Prop where
  sub : A ⊆ P
  gen : General (both P)
  symm : SymmetricAtZero (P \ A)
  nz : 0 ∉ both P
  disk : ∀ x ∈ P, x ∉ A → ‖x‖ < 1/2
  size : P.card = A.card+2*k
  sizeBoth : (both P).card = (both A).card+2*k
  dirs : (codes P).card = (codes A).card+k*(both A).card+k^2

theorem grown (hu : ∀ x ∈ A, ‖x‖ = 1) (k : ℕ) : ∃ P, Grown P A k := by
  induction k with
  | zero =>
    have ht : Phase.UnitSet (both A) := by
      intro x hx
      rcases mem_both.mp hx with hx|hx
      · exact hu _ hx
      rw [←norm_neg,hu _ hx]
    exact ⟨A,Subset.refl _,ht.general,by simp [SymmetricAtZero],
      fun h => unit_ne (ht _ h) rfl,fun x h hn => (hn h).elim,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨P,g⟩ := ih
    obtain ⟨p,hp,hf⟩ := fresh_open (insert 0 (both P))
      (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1/2)) ⟨0,Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball,dist_zero_right] at hp
    obtain ⟨hp₀,h₁,h₂⟩ := pair_notMem (both_symm _) hf
    have hs : P ⊆ both P := subset_union_left
    have h₃ : p ∉ P := fun h => h₁ (hs h)
    have h₄ : -p ∉ insert p P := fun h => h₂ (insert_subset_insert _ hs h)
    refine ⟨insert (-p) (insert p P),g.sub.trans ((subset_insert ..).trans (subset_insert ..)),
      by rw [both_pair];exact general_pair g.gen (both_symm _) g.nz hf,?_,?_,?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      rcases mem_insert.mp hx with rfl|hx
      · rw [neg_neg]
        exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_self ..),fun ht => h₃ (g.sub ht)⟩
      rcases mem_insert.mp hx with rfl|hx
      · exact mem_sdiff.mpr ⟨mem_insert_self ..,fun ht => h₄ (mem_insert_of_mem (g.sub ht))⟩
      exact sdiff_subset_sdiff ((subset_insert ..).trans (subset_insert ..)) (Subset.refl _)
        (g.symm _ (mem_sdiff.mpr ⟨hx,hn⟩))
    · rw [both_pair]
      simp [g.nz,hp₀.symm,Ne.symm (neg_ne_zero.mpr hp₀)]
    · intro x hx hn
      simp only [mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · rwa [norm_neg]
      · exact hp
      exact g.disk x hx hn
    · rw [card_insert_of_notMem h₄,card_insert_of_notMem h₃,g.size];omega
    · rw [both_pair,card_insert_of_notMem h₂,card_insert_of_notMem h₁,g.sizeBoth];omega
    rw [add_pair_exact g.nz hf,g.dirs,g.sizeBoth];ring

theorem Grown.center (g : Grown P A k) (hh : 0 < h) (he : Even h) (ha : OneLayer A h) :
    codes (insert 0 P) = codes P := by
  have hz : 0 ∉ P := fun h => g.nz (mem_union_left _ h)
  rw [codes_insert hz,union_eq_left]
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  rw [fan,sub_zero]
  by_cases hx' : x ∈ A
  · apply codes_mono g.sub
    rw [Trim.old hh he ha,code_unit (roots_unit hh (ha.sub hx')),pow_two]
    exact mul_mem_roots hh (ha.sub hx') (ha.sub hx')
  have hn : x ≠ 0 := fun h => hz (h ▸ hx)
  have ht := (mem_sdiff.mp (g.symm _ (mem_sdiff.mpr ⟨hx,hx'⟩))).1
  rw [←Chord.pole_code hn]
  exact code_sub_mem ht hx (fun h => hn (neg_eq_self.mp h))

theorem Grown.apex (g : Grown P A k) (hh : 0 < h) (he : Even h) (ha : OneLayer A h) :
    ∃ p : ℂ, ‖p‖ < 1/2 ∧ p ∉ insert 0 P ∧
      (codes (insert p (insert 0 P))).card =
        h + (k+1)*A.card + k*imbalance A + (k+1)^2 := by
  obtain ⟨p,hp,hf⟩ := fresh_open (insert 0 P)
    (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1/2)) ⟨0,Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball,dist_zero_right] at hp
  have hz : 0 ∉ P := fun h => g.nz (mem_union_left _ h)
  have hd : Disjoint (codes (insert 0 P)) ((insert 0 P).image (fan p)) := by
    apply disjoint_left.mpr
    intro d hd he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact hf.2 x hx hd
  refine ⟨p,hp,hf.1,?_⟩
  rw [codes_insert hf.1,card_union_of_disjoint hd,g.center hh he ha,card_image_of_injOn hf.inj,
    card_insert_of_notMem hz,g.size,g.dirs,ha.card hh]
  have hs : A.card ≤ (both A).card := card_le_card subset_union_left
  have hb : (both A).card = A.card+imbalance A := (Nat.add_sub_of_le hs).symm
  rw [hb]
  ring

end LinearBound

end Directions
