module

public import Directions.Conic.PencilRank

/-!
# Canonical observation points and their line occupancy
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Directions.ViewPencils
open Grid

variable {D : Finset ℝ} {L R : ℕ} {u v w e f g : ℝ}

open Wiring

variable {P : Finset ℂ} {a b p : ℂ} {K i : ℕ}

def point (q : ℝ × ℝ × ℝ) : ℂ :=
  let x := (q.1-q.2.2)/(q.2.1-q.2.2)
  ⟨x,q.2.1*x⟩

def clean (u : ℝ) (q : ℝ × ℝ × ℝ) : Prop :=
  q.1 = u ∧ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2

def panel (P : Finset ℂ) (L K i : ℕ) (u : ℝ) :=
  ((window P L K i).filter (clean u)).image point

theorem keys_mem {q : ℝ → ℕ} (h : (u,e,f) ∈ keys D q) : u∈D ∧ e∈D ∧ f∈D := by
  obtain ⟨⟨u',v,w,e'⟩,h,h'⟩ := mem_biUnion.mp h
  obtain ⟨⟨f',g⟩,hp,he⟩ := mem_image.mp h'
  change (u',e',f')=(u,e,f) at he
  cases he
  have hl := (mem_labels.mp h).1
  exact ⟨hl.1,hl.2.2.2,(mem_product.mp (mem_filter.mp hp).1).1⟩

theorem panel_card (P : Finset ℂ) (L K i : ℕ) (u : ℝ) :
    (panel P L K i u).card ≤ ((window P L K i).filter fun t => t.1=u).card := by
  refine card_image_le.trans (card_le_card ?_)
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

theorem panel_sum (P : Finset ℂ) (L K i : ℕ) (A : Finset ℝ) :
    ∑ u ∈ A, (panel P L K i u).card ≤ (window P L K i).card := by
  refine (sum_le_sum (fun u _ => panel_card P L K i u)).trans ?_
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le .. 

theorem panel_witness (h : p∈panel P L K i u) :
    ∃ e ∈ belt (slopeSet P) K i, ∃ f ∈ belt (slopeSet P) K i,
      e≠u ∧ p.re≠0 ∧ p.re≠1 ∧ p.im=e*p.re ∧ p.im-u=f*(p.re-1) := by
  obtain ⟨⟨v,e,f⟩,hh,rfl⟩ := mem_image.mp h
  obtain ⟨hi,hclean⟩ := mem_filter.mp hh
  obtain ⟨rfl,hve,hvf,hef⟩ : v=u ∧ v≠e ∧ v≠f ∧ e≠f := hclean
  obtain ⟨_,he,hf⟩ := keys_mem hi
  simp only [point]
  refine ⟨e,he,f,hf,hve.symm,div_ne_zero (sub_ne_zero.mpr hvf) (sub_ne_zero.mpr hef),?_,rfl,?_⟩
  · intro hx
    have := (div_eq_one_iff_eq (sub_ne_zero.mpr hef)).mp hx
    apply hve
    linarith
  · field_simp
    ring

def cutPoint (l : ℂ) (r s d : ℝ) : ℂ :=
  let x := (l.im+s-d*r)/(l.re-d)
  ⟨x,l.re*x-l.im⟩

theorem ray_cut {l p : ℂ} {r s d : ℝ} (h : ST.Hit l p) (ha : l.re*r-l.im≠s)
    (hp : p.im-s=d*(p.re-r)) : cutPoint l r s d=p := by
  change l.re*p.re-l.im=p.im at h
  have hn : l.re≠d := by
    intro he
    rw [←he] at hp
    apply ha
    linear_combination hp + h
  have he : (l.im+s-d*r)/(l.re-d)=p.re := by
    apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
    linear_combination -hp - h
  exact Complex.ext he (by simp only [cutPoint,he,h])

theorem panel_line (l : ℂ) (hk : 0 < K) :
    ((panel P L K i u).filter (ST.Hit l)).card ≤ K := by
  refine le_trans ?_ (belt_card (E:=slopeSet P) (i:=i) hk)
  by_cases h : l.im=0
  · apply card_le_card_of_surjOn (cutPoint l 1 u)
    intro p hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    obtain ⟨e,_,f,hf,heu,hp₀,_,he,hf'⟩ := panel_witness hp
    refine ⟨f,hf,ray_cut hl ?_ hf'⟩
    change l.re*p.re-l.im=p.im at hl
    intro he'
    rw [h,mul_one,sub_zero] at he'
    rw [he',h,sub_zero,he] at hl
    exact heu (mul_right_cancel₀ hp₀ hl.symm)
  · apply card_le_card_of_surjOn (cutPoint l 0 0)
    intro p hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    obtain ⟨e,he,_,_,_,_,_,he',_⟩ := panel_witness hp
    exact ⟨e,he,ray_cut hl (by simpa using h) (by simpa using he')⟩

end Directions.ViewPencils
