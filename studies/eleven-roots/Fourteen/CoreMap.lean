/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Fiber
public import Fourteen.Carrier

/-!
# The two ends of a diameter occur and disappear together
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion

variable {F : Form} {A B X : Finset ℂ} {x y z : ℂ} {h : ℕ}

theorem Carries.canonical (g : Carries F A B) (hm : F.Mixed)
    (ha : Extremal A) (hb : Extremal B) : torsion F = (A : Set ℂ) := by
  have hs : (A : Set ℂ) ⊆ torsion F := by
    intro u hu
    obtain ⟨v,hv,he⟩ := g.into u hu
    exact ⟨ha.torsion_mem hu,_,hb.torsion_mem hv,he⟩
  obtain ⟨k,hk,hi⟩ := common_order hs
  exact realization hk (hi.trans (filter_subset ..)) ha.1 g.proper hm
    (fun _ h => (mem_filter.mp (hi h)).2)

theorem Carries.paired (g : Carries F A B) (hm : F.Mixed)
    (ha : Extremal A) (hb : Extremal B) :
    ∃ x ∈ A, -x ∈ A ∧ ∃ y ∈ B, -y ∈ B ∧ F.Holds x y ∧ F.Holds (-x) (-y) := by
  obtain ⟨k,hk,hi⟩ := realized g.proper hm
  have he : A = dom F k := coe_injective ((g.canonical hm ha hb).symm.trans hi)
  have hd : (dom F k).card=14 := he ▸ ha.1
  have d := graph_sample (h:=k) g.proper hm
  obtain ⟨u,hu,hv⟩ := maximal_antipodal d hk hd
  have h₁ := d.holds u hu
  have hev : Even k := by
    rcases Nat.even_or_odd k with h|h
    · exact h
    have := d.odd h
    omega
  have hs (t : ℂ) (ht : t ∈ roots k) : -t ∈ roots k := by
    rw [mem_roots hk,hev.neg_pow]
    exact (mem_roots hk).mp ht
  have hx : u ∈ A := by rwa [he]
  have hx' : -u ∈ A := by
    rw [he]
    exact mem_filter.mpr ⟨hs _ (d.hx u hu),_,hs _ (d.hy u hu),hv⟩
  have h₂ : value F (-u) = -value F u := value_eq g.proper hv
  exact ⟨u,hx,hx',_,(g.eval_mem hx).1,h₂ ▸ (g.eval_mem hx').1,h₁,hv⟩

theorem Carries.axis (g : Carries F A B) (hm : F.Mixed) (ha : Extremal A)
    (hb : Extremal B) (hx : x ∈ A) (hx' : -x ∈ A) (he : F.Holds x y) :
    -y ∈ B ∧ F.Holds (-x) (-y) := by
  obtain ⟨u,hu,hu',v,hv,hv',h₁,h₂⟩ := g.paired hm ha hb
  rcases ha.unique_axis hu hu' hx hx' with h|h
  · subst x
    rw [g.proper.unique he h₁]
    exact ⟨hv',h₂⟩
  subst x
  rw [g.proper.unique he h₂,neg_neg,neg_neg]
  exact ⟨hv,h₁⟩

theorem Carries.core_iff (g : Carries F A B) (hm : F.Mixed) (ha : Extremal A)
    (hb : Extremal B) (hx : x ∈ A) (hy : y ∈ B) (he : F.Holds x y) :
    x ∈ core A ↔ y ∈ core B := by
  simp only [core,mem_filter,hx,hy,true_and]
  exact not_congr ⟨fun h => (g.axis hm ha hb hx h he).1,
    fun h => (g.reverse.axis (swap_mixed hm) hb ha hy h (swap_iff.mpr he)).1⟩

theorem Carries.image_mem (g : Carries F A B) (hs : X ⊆ A) :
    X.image (value F) ⊆ B ∧ (X.image (value F)).card = X.card := by
  refine ⟨image_subset_iff.mpr fun _ h => (g.eval_mem (hs h)).1,card_image_of_injOn ?_⟩
  intro x hx y hy e
  exact g.proper.inject (g.eval_mem (hs hx)).2 (by rw [e]; exact (g.eval_mem (hs hy)).2)

end Fourteen
