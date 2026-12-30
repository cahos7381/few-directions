/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AnglePick
public import Frontier.Flows.RichTargetGrid

/-!
# A five-direction record with the selected partner
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

def border (S L t : ℕ) := t%S < L ∨ S ≤ t%S+L

theorem core (hs : 0 < S) (hb : ¬border S L t) (hj : Close L t j) :
    j/S = t/S := by
  have hm := Nat.mod_add_div t S
  have hn := Nat.mod_add_div j S
  have hl := Nat.mod_lt j hs
  unfold border at hb
  unfold Close at hj
  rcases lt_trichotomy (j/S) (t/S) with h|h|h
  · have := Nat.mul_le_mul_left S (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega
  · exact h
  have := Nat.mul_le_mul_left S (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  omega

def nearby (P : Finset ℂ) (L t : ℕ) :=
  (Icc (t-L) (t+L)).image (fun j => wrap (tilt P j))

theorem nearby_size (P : Finset ℂ) (L t : ℕ) : (nearby P L t).card ≤ 2*L+1 := by
  apply card_image_le.trans
  rw [Nat.card_Icc]
  omega

theorem record (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hy : y ∈ P)
    (hne : x ≠ y) (h : Close L t (tick P x y)) :
    code (y-x) ∈ nearby P L t := by
  unfold Close at h
  refine mem_image.mpr ⟨tick P x y,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  have he : Wiring.Edge P (tick P x y) x y := ⟨hx,hy,hne,rfl⟩
  rw [he.tilt_eq]
  rcases lt_or_gt_of_ne (hc.re_ne hx hy hne) with h|h
  · exact slope_code h
  rw [slope_symm,code_sub_swap]
  exact slope_code h

theorem nonflat (hy : x ≠ y) (hz : y ≠ z) (he : tick P y z ≠ tick P x y) :
    ¬ Collinear ℝ ({x,y,z} : Set ℂ) := by
  intro hh
  have hc : Collinear ℝ ({y,x,z} : Set ℂ) := by rwa [Set.insert_comm]
  have h := (collinear_iff_code hy.symm hz).mp hc
  apply he
  rw [tick_symm P x y,tick,tick,slope,slope,h]

theorem pin (hc : Rank.Projection.Clean P) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y)
    {f : ℂ → ℂ} (hp : f x ∈ P) (hn : x ≠ f x)
    (he : ∀ j, Column P L (tick P x y) j →
      |level (tilt P j) (f x-x)| ≤ 128*|level (tilt P j) (u-x)|)
    (hy' : Bracket P L (tick P x y) x u y) (hz : Observer P L (tick P x y) x u y z)
    (h₁ : tick P y z ≠ tick P (f x) y) :
    LineBound.GoodColumn P f (nearby P L (tick P x y)) x y := by
  obtain ⟨hz,hxz,hyz,h₂,h₃,h₄,h₅⟩ := hz
  obtain ⟨hpy,h₆⟩ := hy'.cross hc hp hy he
  obtain ⟨hpz,h₇⟩ := h₅.cross hc hp hz he
  refine ⟨z,⟨⟨hx,hp,hy,hz,hn,hxy,hxz,hpy,hpz,hyz⟩,
    nonflat hxy hyz h₂,nonflat hpy hyz h₁⟩,?_⟩
  simp only [Sift.word,Sift.words,mem_product]
  exact ⟨record hc hx hz hxz h₃,record hc hx hy hxy ⟨by omega,by omega⟩,
    record hc hy hz hyz h₄,record hc hp hz hpz h₇,record hc hp hy hpy h₆⟩

theorem good_column (hc : Rank.Projection.Clean P) (hs : 0 < S) (hr : S*S ≤ R)
    (hw : (x,y) ∈ witnesses P L R) (hk : tick P x y/S = k)
    (hb : ¬border S L (tick P x y)) (hp : ¬failure P S k x) :
    LineBound.GoodColumn P (pick P S k) (nearby P L (tick P x y)) x y := by
  obtain ⟨hh,hu⟩ := mem_filter.mp hw
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hh
  obtain ⟨u,hu,hxu,hd,ho,hy',z,w,hz,hw,hzw⟩ := hu
  dsimp only at ho hz hw hzw hxy hx hy hxu hd hy'
  have h₀ : Wiring.Edge P (tick P x y) x y := ⟨hx,hy,hxy,rfl⟩
  have ht := strip_bounds hs (mem_filter.mpr ⟨mem_range.mpr h₀.bound,hk⟩)
  have hu' : u ∈ eligible P x (k/S*S*S) ((k/S+1)*S*S) := by
    apply eligible_mem hu hxu hd
    rw [add_mul,one_mul,add_mul] at ht ⊢
    omega
  have hrep := pick_ok hp
  have he (j) (hj : Column P L (tick P x y) j) :=
    hrep.2 j (mem_filter.mpr ⟨mem_range.mpr hj.2.1,(core hs hb hj.1).trans hk⟩) hj.2.2 u hu'
  have hy₀ := hy'
  obtain ⟨i,j,hi,_⟩ := hy₀
  have hh (z : ℂ) := pin hc hx hy hxy (z:=z) (f:=pick P S k) hrep.1 (he _ hi).1 (fun j hj => (he _ hj).2)
  by_cases h : tick P y z = tick P (pick P S k x) y
  · exact hh _ hy' hw (fun he => hzw (h.trans he.symm))
  exact hh _ hy' hz h

end Directions.BandGap.Lift.Angles
