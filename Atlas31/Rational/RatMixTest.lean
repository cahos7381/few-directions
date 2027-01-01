/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Rational.RatMixFrame
public import Critical31.Graph.CriticalMixedTree

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open IndexedSpokes.RatWindow

namespace MixCert.Catalog

/-! Four alternatives when the current prefix is already the whole half-turn. -/

variable {m : List ℕ} {w : Atlas.Chart} {f : ℕ → ℕ → V}

def circle (m : List ℕ) (f : ℕ → ℕ → V) : List V :=
  let mid := (List.range (m.length-1)).flatMap fun i =>
    f (i+1) 0 :: (List.range (n m i)).flatMap fun a =>
      (List.range (n m (i+1))).map fun b => f i a + f (i+1) b
  (f 0 0 :: mid) ++
    (List.range (n m (m.length-1))).flatMap fun a =>
      (List.range (n m 0)).map fun b => f (m.length-1) a - f 0 b

theorem circle_sound (H : Atlas.Complete m w) (F : Fits m w f)
    {z : ℂ} (hz : z ∈ Atlas.circleLabels m w) : ∃ p ∈ circle m f, p.At z := by
  have hs := H.many
  simp only [Atlas.circleLabels,mixedLabels,circle,List.mem_append,List.mem_cons,
    List.mem_flatMap,List.mem_map,List.mem_range] at hz ⊢
  rcases hz with (rfl|⟨i,hi,rfl|⟨a,ha,b,hb,rfl⟩⟩)|⟨a,ha,b,hb,rfl⟩
  · exact ⟨_,Or.inl (Or.inl rfl),F 0 0 (by omega) (H.full.pos _ (by omega))⟩
  · exact ⟨_,Or.inl (Or.inr ⟨i,hi,Or.inl rfl⟩),F _ _ (by omega) (H.full.pos _ (by omega))⟩
  · exact ⟨_,Or.inl (Or.inr ⟨i,hi,Or.inr ⟨a,ha,b,hb,rfl⟩⟩),
      (F _ _ (by omega) ha).add (F _ _ (by omega) hb)⟩
  exact ⟨_,Or.inr ⟨a,ha,b,hb,rfl⟩,(F _ _ (by omega) ha).sub (F _ _ (by omega) hb)⟩

inductive Test where
  | off
  | diff (i a j b : ℕ)
  | wrap (a b : ℕ)
  | model (i : ℕ) (u v : V)

def pass (A : List Atlas.Spec) (m : List ℕ) (f : ℕ → ℕ → V) : Test → Bool
  | .off => level m f
  | .diff i a j b =>
      decide (i < j ∧ j < m.length ∧ a < n m i ∧ b < n m j) &&
        (circle m f).all fun p => (f i a - f j b).cross p != 0
  | .wrap a b =>
      let j := m.length-1
      decide (a+1 < n m j ∧ b+1 < n m 0) &&
        (f j (a+1)-f 0 (b+1)).cross (f j a-f 0 b) != 0
  | .model i u v => lookup A m f i u v

theorem pass_sound {A : List Atlas.Spec} {t : Test} (H : Atlas.Complete m w)
    (F : Fits m w f) (h : pass A m f t = true) : Atlas.Listed A (Atlas.shape m w) := by
  have hs := H.many
  cases t with
  | off =>
    apply False.elim
    apply H.off
    intro i a hi hj ha
    obtain ⟨hr,he⟩ := level_sound F h i hi hj
    rwa [show a=0 by omega]
  | diff i a j b =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne] at h
    obtain ⟨⟨hi,hj,ha,hb⟩,hn⟩ := h
    obtain ⟨z,hz,hd⟩ := H.diff _ _ _ _ hi hj ha hb
    obtain ⟨p,hp,hz⟩ := circle_sound H F hz
    exact False.elim (hn _ hp (((F _ _ (by omega) ha).sub (F _ _ hj hb)).cross_zero hz hd))
  | wrap a b =>
    simp only [pass,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    obtain ⟨⟨ha,hb⟩,hn⟩ := h
    exact False.elim (hn (((F _ _ (by omega) ha).sub (F _ _ (by omega) hb)).cross_zero
      ((F _ _ (by omega) (by omega)).sub (F _ _ (by omega) (by omega))) (H.wrap _ _ ha hb)))
  | model i u v => exact lookup_sound F h

end MixCert.Catalog

end Directions.Critical
