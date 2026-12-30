/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpOrbit

/-!
# Packing the rotated pairs
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp.Seed

open LinearBound
variable {h k d B : ℕ} {p q x y : ℂ} {T : Finset ℂ}

def Separated (h : ℕ) (T : Finset ℂ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, incident h x y → y=x ∨ y = -x

theorem new_pair (g : Seed h p B d) (ht : T ⊆ layer h p)
    (hs : SymmetricAtZero T) (hn : 15*T.card < h) :
    ∃ x ∈ layer h p, x ∉ T ∧
      ∀ y ∈ T, ¬ incident h y x ∧ ¬ incident h y (-x) := by
  have hu := card_biUnion_le_card_mul T (banned h p) 14 (fun _ hy => g.few (ht hy))
  have hc := card_union_le T (T.biUnion (banned h p))
  obtain ⟨x,hx,he⟩ := exists_mem_notMem_of_card_lt_card
    (show (T ∪ T.biUnion (banned h p)).card < (layer h p).card by
      rw [card_layer g.wheel.pos g.wheel.nz];omega)
  have ho : x ∉ T := fun hx => he (mem_union_left _ hx)
  have hf (y) (hy : y ∈ T) : ¬ incident h y x := by
    intro hh
    exact he (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr
      ⟨mem_erase.mpr ⟨fun e => ho (e.symm ▸ hy),hx⟩,hh⟩⟩))
  refine ⟨x,hx,ho,fun y hy => ⟨hf y hy,?_⟩⟩
  intro hh
  exact hf _ (hs _ hy) (by simpa using g.incident_neg hh)

theorem separate (hs : Separated h T)
    (hx : ∀ y ∈ T, ¬ incident h y x ∧ ¬ incident h y (-x)) :
    Separated h (insert (-x) (insert x T)) := by
  intro u hu v hv he
  simp only [mem_insert] at hu hv
  rcases hu with rfl|rfl|hu
  · rcases hv with rfl|rfl|hv
    · exact Or.inl rfl
    · exact Or.inr (neg_neg _).symm
    exact ((hx _ hv).2 (incident_comm he)).elim
  · rcases hv with rfl|rfl|hv
    · exact Or.inr rfl
    · exact Or.inl rfl
    exact ((hx _ hv).1 (incident_comm he)).elim
  rcases hv with rfl|rfl|hv
  · exact ((hx _ hu).2 he).elim
  · exact ((hx _ hu).1 he).elim
  exact hs _ hu _ hv he

theorem core (g : Seed h p B d) : codes (roots h) = roots h :=
  Trim.old g.wheel.pos g.wheel.even (OneLayer.of_dense g.wheel.pos
    (Subset.refl _) (by rw [card_roots g.wheel.pos];have := g.wheel.big;omega))

theorem increment (g : Seed h p B d) (ht : T ⊆ layer h p)
    (hs : SymmetricAtZero T) (hx : x ∈ layer h p) (hn : x ∉ T) :
    (codes (roots h ∪ insert (-x) (insert x T))).card + d ≤
      (codes (roots h ∪ T)).card + h := by
  let S := roots h ∪ T
  let U := codes S
  let V := codes (Wheel.points h x)
  have hv := (g.rotate hx).wheel
  have hu : SymmetricAtZero S := by
    intro z hz
    exact mem_union.mpr ((mem_union.mp hz).imp (fun h => Moving.neg_root hv.pos hv.even h)
      (hs _))
  have hh : x ∉ S :=
    fun h => (mem_union.mp h).elim (disjoint_left.mp g.disjoint hx) hn
  have hr : roots h ⊆ U := by
    rw [←g.core]
    exact codes_mono subset_union_left
  have hr' : roots h ⊆ V := by
    rw [←g.core]
    exact codes_mono ((subset_insert ..).trans ((subset_insert ..).trans (subset_insert ..)))
  have hc : (insert 0 S).image (fan x) ⊆ U ∪ V := by
    apply image_subset_iff.mpr
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_union_left _ (hr (by rw [fan,zero_sub,code_neg];exact hv.axis))
    rcases mem_union.mp hz with hz|hz
    · exact mem_union_right _ (code_sub_mem (by rw [Wheel.mem];tauto)
        (by rw [Wheel.mem];tauto) (fun h => hh (mem_union_left _ (h ▸ hz))))
    exact mem_union_left _ (hr (g.old (ht hz) hx (fun h => hn (h ▸ hz))))
  have h₀ := card_le_card (subset_inter hr hr')
  rw [card_roots hv.pos] at h₀
  have h₁ := card_union_add_card_inter U V
  have h₂ : V.card + d ≤ 2*h := by
    unfold V
    rw [←card_lines]
    exact (g.rotate hx).cost
  rw [union_insert,union_insert,add_codes hu hv.nz hh]
  have h₃ := card_le_card (union_subset (show U ⊆ U ∪ V from subset_union_left) hc)
  change (U ∪ (insert 0 S).image (fan x)).card + d ≤ U.card + h
  omega

theorem select (g : Seed h p B d) (hk : 30*k ≤ h) :
    ∃ T ⊆ layer h p, SymmetricAtZero T ∧ T.card = 2*k ∧ Separated h T ∧
      (codes (roots h ∪ T)).card + d*k ≤ (k+1)*h := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,by simp [SymmetricAtZero],by simp,
      by simp [Separated],by simp [g.core,card_roots g.wheel.pos]⟩
  | succ k ih =>
    obtain ⟨T,ht,hs,hc,hg,hm⟩ := ih (by omega)
    obtain ⟨x,hx,hn,hf⟩ := g.new_pair ht hs (by omega)
    have hu : -x ∉ insert x T := by
      intro hh
      rcases mem_insert.mp hh with he|hh
      · exact g.nz hx (neg_eq_self.mp he)
      exact hn (by simpa using hs _ hh)
    refine ⟨_,insert_subset (g.opposite hx) (insert_subset hx ht),?_,?_,separate hg hf,?_⟩
    · intro y hy
      simp only [mem_insert] at hy ⊢
      rcases hy with rfl|rfl|hy
      · simp
      · exact Or.inl rfl
      exact Or.inr (Or.inr (hs _ hy))
    · rw [card_insert_of_notMem hu,card_insert_of_notMem hn,hc];omega
    linarith only [hm,g.increment ht hs hx hn]

end Directions.BandGap.Lift.CapSharp.Seed
