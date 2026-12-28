module

public import Directions.Rigidity.Trace27GridStream

/-!
# The stream function is constant around each omitted vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff.Lattice

open scoped Classical
variable {n i j : ℕ} {t B R h M : ℝ} {u : ℕ → ℕ → ℝ}
variable {X Y : Mesh}


theorem Silent.around (h : Silent n u t X Y) (ha : (i,j) ∉ nodes n u t) :
    stream X (i+1) j = stream X i j ∧ stream X i (j+1) = stream X i j ∧
    stream X (i+1) (j+1) = stream X i j := by
  obtain ⟨a,b,c,_⟩ := h.absent ha
  rw [stream_up X (i+1),h.right,stream_up,a,b,c,add_zero,sub_zero,add_zero]
  exact ⟨rfl,rfl,rfl⟩

theorem Silent.left (h : Silent n u t X Y) (j : ℕ) : stream X 0 j = 0 := by
  simp [stream,h.x₀]

theorem Silent.last (h : Silent n u t X Y) (j : ℕ) : stream X (n+1) j = 0 := by
  apply sum_eq_zero
  intro k _
  exact h.east_edge _ _ (by simp [east_mem])

theorem Silent.top (h : Silent n u t X Y) (i : ℕ) : stream X i (n+1) = 0 := by
  induction i with
  | zero => exact h.left _
  | succ i ih =>
    rw [h.right,ih,h.north_edge _ _ (by simp [north_mem]),sub_zero]

theorem Silent.inside (h : Silent n u t X Y) (hi : i ≤ n) (hj : j ≤ n) (ht : t < u i j)
    (hp : stream X i j ≠ 0) : 0 < i ∧ i < n ∧ 0 < j ∧ j < n := by
  obtain ⟨a,b,_⟩ := h.around (i:=i) (j:=j) (by simp [nodes_mem,not_le.mpr ht])
  refine ⟨Nat.pos_of_ne_zero ?_,hi.lt_of_ne ?_,Nat.pos_of_ne_zero ?_,hj.lt_of_ne ?_⟩
  · rintro rfl
    exact hp (h.left j)
  · rintro rfl
    exact hp (a.symm.trans (h.last j))
  · rintro rfl
    exact hp (by simp [stream])
  · rintro rfl
    exact hp (b.symm.trans (h.top i))

theorem Silent.high (h : Silent n u t X Y) (rise : rising n u)
    (hi : i ≤ n) (hj : j ≤ n) (ht : t < u i j) : stream X i j = 0 := by
  by_contra hz
  let S := (rect (n+1) (n+1)).filter fun p => t < level u p ∧ stream X p.1 p.2 ≠ 0
  have hs (a b : ℕ) : (a,b) ∈ S ↔ a ≤ n ∧ b ≤ n ∧ t < u a b ∧ stream X a b ≠ 0 := by
    unfold S
    rw [mem_filter,rect,mem_product]
    simp [level,and_assoc]
  obtain ⟨⟨a,b⟩,hp,hm⟩ := exists_max_image S (level u)
    ⟨(i,j),(hs i j).mpr ⟨hi,hj,ht,hz⟩⟩
  obtain ⟨ha,hb,hu,hx⟩ := (hs a b).mp hp
  obtain ⟨ha₀,ha',hb₀,hb'⟩ := h.inside ha hb hu hx
  have hr {c d : ℕ} (hc : c ≤ n) (hd : d ≤ n) (he : u a b < u c d)
      (heq : stream X c d = stream X a b) : False :=
    he.not_ge (hm (c,d) ((hs c d).mpr ⟨hc,hd,hu.trans he,heq ▸ hx⟩))
  obtain ⟨hx₁,hx₂,_⟩ := h.around (i:=a) (j:=b) (by simp [nodes_mem,hu.not_ge])
  rcases rise a b ha₀ ha' hb₀ hb' with q|q|q|q
  · apply hr (by omega) hb q
    have hw := (h.around (i:=a-1) (j:=b) (by simp [nodes_mem,(hu.trans q).not_ge])).1.symm
    rwa [Nat.sub_add_cancel ha₀] at hw
  · exact hr ha' hb q hx₁
  · apply hr ha (by omega) q
    have hw := (h.around (i:=a) (j:=b-1) (by simp [nodes_mem,(hu.trans q).not_ge])).2.1.symm
    rwa [Nat.sub_add_cancel hb₀] at hw
  · exact hr ha hb' q hx₂

end Wolff.Lattice

end Directions
