/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankBasis

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Symmetric coordinate boxes and bounded carries for a finite lattice extension. -/

namespace ComplexGap

namespace Rank

variable {G : Type*} {D E : Finset G} {n m : ℕ} {a b : E → ℤ}

def cube (E : Finset G) (n : ℕ) : Finset (E → ℤ) :=
  Fintype.piFinset fun _ => Ico (-(n:ℤ)) (n:ℤ)

theorem cube_mem : a ∈ cube E n ↔ ∀ t : E, -(n:ℤ) ≤ a t ∧ a t < (n:ℤ) := by
  simp only [cube,Fintype.mem_piFinset,mem_Ico]

theorem cube_count (E : Finset G) (n : ℕ) : (cube E n).card = (2*n)^E.card := by
  have he : ((n:ℤ)- -n).toNat = 2*n := by omega
  simp only [cube,Fintype.card_piFinset,Int.card_Ico,he,prod_const,card_univ,Fintype.card_coe]

theorem cube_add (ha : a ∈ cube E n) (hb : b ∈ cube E m) : a+b ∈ cube E (n+m) := by
  rw [cube_mem] at *
  intro t
  rw [Pi.add_apply]
  have hu := ha t
  have hv := hb t
  omega

theorem cube_mono (E : Finset G) (h : n ≤ m) : cube E n ⊆ cube E m := by
  intro x hx
  apply cube_mem.mpr
  intro t
  have hu := cube_mem.mp hx t
  omega

theorem cube_exhaust (a : E → ℤ) : ∃ n : ℕ, a ∈ cube E n := by
  refine ⟨(univ : Finset E).sup (fun t => (a t).natAbs)+1,cube_mem.mpr ?_⟩
  intro t
  have h := le_sup (f:= fun t => (a t).natAbs) (mem_univ t)
  omega

theorem cube_zero (E : Finset G) {n : ℕ} (hn : 0<n) : (0:E → ℤ) ∈ cube E n := by
  apply cube_mem.mpr
  intro t
  simp [hn]

variable [AddCommGroup G]

theorem finite_cells (h : ∀ x∈D, ∃ m : ℕ, 0<m ∧ ∃ a : E → ℤ, m • x = value E a) :
    ∃ R : Finset G, 0∈R ∧ ∀ r∈R, ∀ x∈D, ∃ s∈R, ∃ a : E → ℤ, r+x=s+value E a := by
  induction D using Finset.induction_on with
  | empty => exact ⟨{0},by simp,by simp⟩
  | @insert g D _ ih =>
    obtain ⟨R,hr,hR⟩ := ih (fun x hx => h x (mem_insert_of_mem hx))
    obtain ⟨m,hm,a,ha⟩ := h g (mem_insert_self _ _)
    let f (p : G × ℕ) := p.1 + p.2 • g
    let W := (R ×ˢ range m).image f
    have hw {t : G} (ht : t∈R) {i : ℕ} (hi : i<m) : t + i • g ∈ W :=
      mem_image.mpr ⟨(t,i),mem_product.mpr ⟨ht,mem_range.mpr hi⟩,rfl⟩
    refine ⟨W,by simpa using hw hr hm,?_⟩
    intro r h₁ x hx
    obtain ⟨⟨t,i⟩,h₂,rfl⟩ := mem_image.mp h₁
    obtain ⟨ht,hi⟩ := mem_product.mp h₂
    change t∈R at ht
    have hi' : i<m := mem_range.mp hi
    change ∃ s∈W, ∃ c:E → ℤ, t+i • g+x=s+value E c
    rcases mem_insert.mp hx with rfl|hx
    · by_cases hu : i+1 < m
      · exact ⟨_,hw ht hu,0,by rw [value_zero,add_zero,add_assoc,succ_nsmul]⟩
      refine ⟨t,by simpa using hw ht hm,a,?_⟩
      rw [add_assoc,←succ_nsmul,show i+1=m by omega,ha]
    obtain ⟨s,hs,b,hb⟩ := hR t ht x hx
    refine ⟨_,hw hs hi',b,?_⟩
    rw [add_right_comm,hb,add_right_comm s]

theorem bound_over {ι : Type*} (I : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i∈I, ∃ m, P i m) (hm : ∀ i n m, n≤m → P i n → P i m) :
    ∃ m, ∀ i∈I, P i m := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨u,hu⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨v,hv⟩ := h i (mem_insert_self _ _)
    refine ⟨u+v,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hm _ _ _ (by omega : v ≤ u+v) hv
    exact hm _ _ _ (by omega : u ≤ u+v) (hu _ hj)

theorem Frame.cells (h : Frame D E) :
    ∃ (R : Finset G) (b : ℕ), 0∈R ∧ 0<b ∧ ∀ r∈R, ∀ x∈D,
      ∃ s∈R, ∃ a ∈ cube E b, r+x=s+value E a := by
  obtain ⟨R,hr,hR⟩ := finite_cells h.multiple
  let P (p : G × G) (m : ℕ) := ∃ s∈R, ∃ a ∈ cube E m, p.1+p.2=s+value E a
  have hp : ∀ p∈R ×ˢ D, ∃ m, P p m := by
    intro p hp
    obtain ⟨ht,hx⟩ := mem_product.mp hp
    obtain ⟨s,hs,a,he⟩ := hR p.1 ht p.2 hx
    obtain ⟨m,hm⟩ := cube_exhaust a
    exact ⟨m,s,hs,a,hm,he⟩
  have hmono : ∀ p n m, n≤m → P p n → P p m := by
    rintro p n m hl ⟨s,hs,a,ha,he⟩
    exact ⟨s,hs,a,cube_mono E hl ha,he⟩
  obtain ⟨m,hm⟩ := bound_over _ P hp hmono
  exact ⟨R,m+1,hr,by omega,fun r hr x hx =>
    hmono (r,x) m (m+1) (by omega) (hm _ (mem_product.mpr ⟨hr,hx⟩))⟩

end Rank

end ComplexGap

end Directions.Critical
