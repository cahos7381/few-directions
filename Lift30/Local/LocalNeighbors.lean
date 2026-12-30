module

public import Lift30.Local.LocalTriangles

/-! # Dense graphs of pairs with separated speeds and bounded exchange times -/

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped Classical

namespace Directions.BandGap.Lift.LocalTriangle
open Directions.LatticeGap

def near (v : ℤ → ℝ) (δ : ℝ) (n : ℕ) (i : ℤ) : Finset ℤ :=
  (ranks n).filter fun j => |v j-v i| < δ

structure Neighbors (g : Tail.Grid ℤ) (n d : ℕ) (B : ℤ → Finset ℤ) : Prop where
  few : ∀ i, 16*(B i).card ≤ (ranks n).card
  edge : ∀ i ∈ ranks n, ∀ j ∈ ranks n, j ∉ B i →
    LocalEdge g (Tail.axis (d*n)) i j ∧ LocalEdge g (Tail.axis (d*n)) j i

variable {v u τ : ℤ → ℝ} {g : Tail.Grid ℤ} {n d : ℕ} {B : ℤ → Finset ℤ}

theorem neighbors (hp : Tail.RankInput g v u τ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ n in atTop, ∃ B, Neighbors g n d B := by
  obtain ⟨δ,hδ,h⟩ := hp.diffuse.uniform hp.speed 16
  obtain ⟨d,h'⟩ := hp.local_of_separated hδ
  refine ⟨d+1,by positivity,?_⟩
  filter_upwards [h,h'] with n hn hl
  have he (i : ℤ) (hi : i ∈ ranks n) (j : ℤ) (hj : j ∈ ranks n)
      (hij : ¬|v j-v i| < δ) : LocalEdge g (Tail.axis ((d+1)*n)) i j := by
    have h₁ := hl (i,j) (mem_product.mpr ⟨hi,hj⟩) hij
    have ha := h₁.2.1
    have hb : d*n ≤ (d+1)*n := Nat.mul_le_mul_right n (Nat.le_succ d)
    simp only [Tail.axis,mem_Icc] at ha
    exact ⟨h₁.1,mem_Icc.mpr (by omega)⟩
  refine ⟨near v δ n,hn,?_⟩
  intro i hi j hj hh
  have h₂ : ¬|v j-v i| < δ := fun ha => hh (mem_filter.mpr ⟨hj,ha⟩)
  exact ⟨he i hi j hj h₂,he j hj i hi (by rwa [abs_sub_comm])⟩

theorem Neighbors.dense (h : Neighbors g n d B) : Dense (ranks n) B n := by
  refine ⟨by rw [ranks_card];omega,?_⟩
  intro i _ j _
  have hi := h.few i
  have hj := h.few j
  rw [ranks_card] at *
  omega

theorem Neighbors.dense_aux (h : Neighbors g n d B)
    {I : Finset ℤ} (hi : 16*((ranks n).card-I.card) ≤ (ranks n).card)
    {C : ℤ → Finset ℤ} (hc : ∀ i ∈ I, 16*(C i).card ≤ (ranks n).card) :
    Dense I (fun i => B i ∪ C i) n := by
  rw [ranks_card] at hi
  refine ⟨by omega,?_⟩
  intro i h₁ j h₂
  have hb (x : ℤ) (hx : x ∈ I) :
      8*(B x ∪ C x).card ≤ 2*n+1 := by
    have h₃ := h.few x
    have h₄ := hc x hx
    have h₅ := card_union_le (B x) (C x)
    rw [ranks_card] at h₃ h₄
    omega
  have h₃ := hb i h₁
  have h₄ := hb j h₂
  dsimp only
  omega

end Directions.BandGap.Lift.LocalTriangle
