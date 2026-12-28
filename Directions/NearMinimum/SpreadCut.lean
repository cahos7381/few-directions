module

public import Directions.NearMinimum.SpreadDense

/-!
# Lines through an observer and the rank variation inside a triangle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}
    {d₁ : ℕ → Tri} {h : ℕ} {f : Form} {wgt : ℂ → ℕ}

def Tri.cross (d : Tri) (f : Form) : Prop :=
  ∃ x ∈ d.pts, ∃ y ∈ d.pts, f.eval x * f.eval y < 0

def cutRows (I : Finset ℕ) (d₁ : ℕ → Tri) (f : Form) := I.filter fun i => (d₁ i).cross f

def Local (I : Finset ℕ) (d₁ : ℕ → Tri) (p : ℂ) (h : ℕ) :=
  ∀ f : Form, f.eval p = 0 → (cutRows I d₁ f).card ≤ h

/-- Only an average is imposed on the worst line through each observer. -/
def Stabbing (I : Finset ℕ) (d₁ : ℕ → Tri) (O : Finset ℂ) (h : ℕ) :=
  ∃ wgt : ℂ → ℕ, (∀ p ∈ O, Local I d₁ p (wgt p)) ∧ (∑ p ∈ O, wgt p) ≤ h*O.card

theorem pencil_cut {Z : Finset ℝ} (hw : ∀ x ∈ D, ∀ y ∈ D,
    rank D x/L < rank D y/L → ∃ w ∈ Z, x<w ∧ w<y)
    (hs : p.re ≠ x.re) (ht : p.re ≠ y.re)
    (hx : slope p x ∈ D) (hy : slope p y ∈ D)
    (hne : rank D (slope p x)/L ≠ rank D (slope p y)/L) :
    (Views.vertical p).eval x * (Views.vertical p).eval y < 0 ∨
    ∃ w ∈ Z, (pencil p w).eval x * (pencil p w).eval y < 0 := by
  rw [vertical_at,vertical_at]
  rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.mpr hs.symm) (sub_ne_zero.mpr ht.symm))
    with h|h
  · exact Or.inl h
  right
  have h₁ : ∃ w ∈ Z, (slope p x-w)*(slope p y-w) < 0 := by
    rcases lt_or_gt_of_ne hne with hl|hl
    · obtain ⟨w,hm,h₁,h₂⟩ := hw _ hx _ hy hl
      exact ⟨w,hm,mul_neg_of_neg_of_pos (sub_neg.mpr h₁) (sub_pos.mpr h₂)⟩
    obtain ⟨w,hm,h₁,h₂⟩ := hw _ hy _ hx hl
    exact ⟨w,hm,mul_neg_of_pos_of_neg (sub_pos.mpr h₂) (sub_neg.mpr h₁)⟩
  obtain ⟨w,hm,h₁⟩ := h₁
  exact ⟨w,hm,by rw [pencil_at hs,pencil_at ht,mul_mul_mul_comm];exact mul_neg_of_pos_of_neg h h₁⟩

def groupIndex (D : Finset ℝ) (L : ℕ) (x : ℝ) := rank D x / L

def closeSet (D : Finset ℝ) (L : ℕ) := Blocks.triples (groupIndex D L) D

theorem Diagram.short_at (a : Diagram P I) (D : Finset ℝ) (hp : p ∈ P) (hl : 0<L)
    (hh : Local I a.d p h) :
    ∃ J : Finset ℕ, J.card ≤ (1+D.card/L)*h ∧ ∀ i ∈ I, i ∉ J →
      p ∉ (a.d i).pts → (∀ x ∈ (a.d i).pts, slope p x ∈ D) → (a.d i).slopes p ∈ closeSet D L := by
  obtain ⟨Z,hz,hw⟩ := separators D hl
  let J := cutRows I a.d (Views.vertical p) ∪ Z.biUnion fun w => cutRows I a.d (pencil p w)
  refine ⟨J,?_,?_⟩
  · rw [add_mul,one_mul]
    apply le_trans (card_union_le ..)
    refine Nat.add_le_add (hh _ (by rw [vertical_at,sub_self])) (card_biUnion_le.trans ?_)
    apply le_trans _ (Nat.mul_le_mul_right h hz)
    exact sum_le_card_nsmul _ _ _ (fun w _ => hh _ (by simp [pencil,Form.eval]))
  intro i hi hn ho hm
  have hs (x : ℂ) (hx : x ∈ (a.d i).pts) : p.re ≠ x.re :=
    fun he => ho ((a.sep hp (Tri.mem (a.valid _ hi) hx) he).symm ▸ hx)
  have he (x y : ℂ) (hx : x ∈ (a.d i).pts) (hy : y ∈ (a.d i).pts) :
      groupIndex D L (slope p x) = groupIndex D L (slope p y) := by
    by_contra hn'
    apply hn
    rcases pencil_cut hw (hs _ hx) (hs _ hy) (hm _ hx) (hm _ hy) hn' with h|⟨w,hw,h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,x,hx,y,hy,h⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hi,x,hx,y,hy,h⟩⟩)
  have hx : (a.d i).a ∈ (a.d i).pts := by simp [Tri.pts]
  have hy : (a.d i).b ∈ (a.d i).pts := by simp [Tri.pts]
  have hz : (a.d i).c ∈ (a.d i).pts := by simp [Tri.pts]
  have hd := a.good hi hp ho
  exact Blocks.mem_triples.mpr ⟨⟨hm _ hx,hm _ hy,hm _ hz⟩,he _ _ hy hx,he _ _ hz hx,
    hd.1,hd.2.1,hd.2.2.1⟩

end Spread

end Views

end Directions
