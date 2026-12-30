module

public import Lift30.Background.Rigidity.Escape28LanternQuad

/-!
# A bounded choice of true direction codes for each limiting displacement
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Escape28.Shift

variable {P : Finset ℂ} {p : ℂ → ℂ} {G : ℂ → Finset ℂ} {a b x y : ℂ} {D K : ℕ}

def accepts (p : ℂ → ℂ) (G : ℂ → Finset ℂ) (x y : ℂ) :=
  x ≠ y ∧ code (p y-p x) ∈ G (y-x)

def words (G : ℂ → Finset ℂ) (a b w : ℂ) : Finset Sift.Five :=
  G b ×ˢ G w ×ˢ G (w-b) ×ˢ G (b-a) ×ˢ G (w-a)

def list (P : Finset ℂ) (G : ℂ → Finset ℂ) (a b : ℂ) :=
  (P-P).biUnion fun w => words G a b w

theorem list_bound (hd : (P-P).card ≤ D*P.card) (hg : ∀ w, (G w).card ≤ K) (a b : ℂ) :
    (list P G a b).card ≤ D*K^5*P.card := by
  unfold list
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ (K^5) _).trans
  · rw [smul_eq_mul]
    exact (Nat.mul_le_mul_right _ hd).trans_eq (by ring)
  intro w _
  simp only [words,card_product]
  exact (Nat.mul_le_mul (hg _) (Nat.mul_le_mul (hg _)
    (Nat.mul_le_mul (hg _) (Nat.mul_le_mul (hg _) (hg _))))).trans_eq (by ring)

theorem Shape.record (h : Shape P (accepts p G) a b x y) :
    Sift.word (p x) (p (x+a)) (p y) (p (x+b)) ∈ list P G a b := by
  refine mem_biUnion.mpr ⟨y-x,mem_sub.mpr ⟨y,h.y_mem,x,h.x_mem,rfl⟩,?_⟩
  have h₁ := h.xz.2
  have h₂ := h.uz.2
  have h₃ := h.zy.2
  have h₄ := h.uy.2
  rw [show x+b-x=b by ring] at h₁
  rw [show x+b-(x+a)=b-a by ring] at h₂
  rw [show y-(x+b)=y-x-b by ring,code_sub_swap] at h₃
  rw [show y-(x+a)=y-x-a by ring] at h₄
  exact mem_product.mpr ⟨h₁,mem_product.mpr ⟨h.xy.2,mem_product.mpr
    ⟨h₃,mem_product.mpr ⟨h₂,h₄⟩⟩⟩⟩

def companion (P : Finset ℂ) (p : ℂ → ℂ) (a t : ℂ) :=
  p (Function.invFunOn p ↑P t+a)

theorem Shape.marked (h : Shape P (accepts p G) a b x y) (hi : Set.InjOn p ↑P) :
    (p x,p y) ∈ Sift.frames (P.image p) (list P G a b) (companion P p a) := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem p h.x_mem,mem_image_of_mem p h.y_mem⟩,
    p (x+b),?_⟩
  simp only [companion,hi.leftInvOn_invFunOn h.x_mem]
  exact ⟨⟨mem_image_of_mem p h.x_mem,mem_image_of_mem p h.u_mem,
    mem_image_of_mem p h.y_mem,mem_image_of_mem p h.z_mem,
    (hi.ne_iff h.x_mem h.u_mem).mpr h.xu.1,(hi.ne_iff h.x_mem h.y_mem).mpr h.xy.1,
    (hi.ne_iff h.x_mem h.z_mem).mpr h.xz.1,(hi.ne_iff h.u_mem h.y_mem).mpr h.uy.1,
    (hi.ne_iff h.u_mem h.z_mem).mpr h.uz.1,(hi.ne_iff h.y_mem h.z_mem).mpr h.zy.1.symm⟩,h.record⟩

def bound (D K : ℕ) := Sift.viewLimit (16*D^2) (D*K^5)+1

theorem displacement (hd : (P-P).card ≤ D*P.card)
    (hp : General (P.image p)) (hi : Set.InjOn p ↑P) (hg : ∀ w, (G w).card ≤ K)
    (hn : bound D K ≤ P.card) :
    P.card^2 < 64*waste P (accepts p G) := by
  by_contra! hw
  have hc : 0 < P.card := by unfold bound at hn; omega
  obtain ⟨a,b,E,he,hf⟩ := shapes hc hd hw
  have hj := card_image_of_injOn hi
  have ht : E.card ≤ (Sift.frames (P.image p) (list P G a b) (companion P p a)).card := by
    apply card_le_card_of_injOn (fun e => (p e.1,p e.2))
    · exact fun e h => (hf e h).marked hi
    intro e ue r ur h
    exact Prod.ext (hi (hf e ue).x_mem (hf r ur).x_mem (congrArg Prod.fst h))
      (hi (hf e ue).y_mem (hf r ur).y_mem (congrArg Prod.snd h))
  have hh := Sift.frames_few (K:=16*D^2) (D₀:=D*K^5) hp
    (by unfold bound at hn; omega) (by rw [hj]; exact list_bound hd hg a b) (companion P p a)
  rw [hj] at hh
  exact hh.not_ge (he.trans (Nat.mul_le_mul_left _ ht))

end Directions.BandGap.Escape28.Shift
