module

public import Addenda.Limits.LoomTiles

/-!
A residue of the starting projection rank selects disjoint stars
whose target sets do not interact. Summing over residues restores
the full weighted star counts.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P : Finset ℂ} {D n L q b k a i j K M r : ℕ} {x y z u v : ℂ}
    {e : ℂ × ℂ} {A : ℕ → ℂ → Finset ℂ}

def Substars (P : Finset ℂ) (K : ℕ) (A : ℕ → ℂ → Finset ℂ) :=
  ∀ b, ∀ x ∈ P, A b x ⊆ star P K b x

def centers (P : Finset ℂ) (K r b : ℕ) := P.filter fun x => stamp P K b x=r

def bucket (P : Finset ℂ) (K : ℕ) (A : ℕ → ℂ → Finset ℂ) (r b : ℕ) :=
  (centers P K r b).biUnion (A b)

def selections (P : Finset ℂ) (a : ℕ) (A : ℕ → ℂ → Finset ℂ) :=
  ∑ b ∈ range a, ∑ x ∈ P, (A b x).card

def seams (P : Finset ℂ) (K a : ℕ) (A : ℕ → ℂ → Finset ℂ) :=
  ∑ b ∈ range a, ∑ x ∈ P, (localEdges P K b (A b x)).card

def loadStars (P : Finset ℂ) (K a : ℕ) (A : ℕ → ℂ → Finset ℂ) :=
  ∑ b ∈ range a, ∑ x ∈ P, ∑ y ∈ A b x, (star P K b y).card

theorem centers_sum (P : Finset ℂ) (hk : 0 < K) (b : ℕ) (f : ℂ → ℕ) :
    (∑ r ∈ range (8*K), ∑ x ∈ centers P K r b, f x) = ∑ x ∈ P, f x := by
  exact sum_fiberwise_of_maps_to (g:=stamp P K b)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))) f

namespace Substars
variable (h : Substars P K A)
include h

theorem sub (hx : x ∈ P) : A b x ⊆ P := (h b x hx).trans (filter_subset ..)

theorem bucket_sub (r b : ℕ) : bucket P K A r b ⊆ P := by
  intro y hy
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hy
  exact h.sub (mem_filter.mp hx).1 hy

theorem separate (hp : Regular P) (hk : 0 < K) (hx : x ∈ centers P K r b)
    (hy : y ∈ centers P K r b) (hu : u ∈ A b x) (hv : v ∈ A b y)
    (he : u=v ∨ v ∈ star P K b u) : x=y := by
  obtain ⟨hx,h₁⟩ := mem_filter.mp hx
  obtain ⟨hy,h₂⟩ := mem_filter.mp hy
  have h₃ := star_near hp hk hx (h _ _ hx hu)
  have h₄ := star_near hp hk hy (h _ _ hy hv)
  have h₅ : label P K b u ≤ label P K b v + 2*K ∧ label P K b v ≤ label P K b u + 2*K := by
    rcases he with rfl|he
    · omega
    exact star_near hp hk (h.sub hx hu) he
  exact stamp_eq hp hx hy (h₁.trans h₂.symm) (by omega) (by omega)

theorem disjoint (hp : Regular P) (hk : 0 < K) (r b : ℕ) :
    Set.PairwiseDisjoint ↑(centers P K r b) (A b) := by
  intro x hx y hy hne
  exact disjoint_left.mpr fun _ hu hv => hne (h.separate hp hk hx hy hu hv (.inl rfl))

theorem bucket_seams (hp : Regular P) (hk : 0 < K) (r b : ℕ) :
    (localEdges P K b (bucket P K A r b)).card ≤
      ∑ x ∈ centers P K r b, (localEdges P K b (A b x)).card := by
  apply le_trans _ (card_biUnion_le (s:=centers P K r b)
    (t:=fun x => localEdges P K b (A b x)))
  apply card_le_card
  intro e he
  obtain ⟨he,hg,h₀,h₁⟩ := mem_filter.mp he
  obtain ⟨x,hx,hu⟩ := mem_biUnion.mp h₀
  obtain ⟨y,hy,hv⟩ := mem_biUnion.mp h₁
  have ht := (mem_filter.mp he).2
  have hm : e.2 ∈ star P K b e.1 :=
    mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp he).1).2,ne_of_apply_ne _ ht.ne,hg⟩
  have hxy := h.separate hp hk hx hy hu hv (.inr hm)
  rw [←hxy] at hv
  exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨he,hg,hu,hv⟩⟩

theorem seams_bound (hp : Regular P) (hk : 0 < K) (hm : (lines P).card ≤ a*K) :
    (∑ r ∈ range (8*K), (internal P K (bucket P K A r)).card) ≤ seams P K a A := by
  simp_rw [inner_eq hp hk hm]
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  apply (sum_le_sum fun r _ => h.bucket_seams hp hk r b).trans_eq
  exact centers_sum P hk b _

theorem load_eq (hp : Regular P) (hk : 0 < K) (a : ℕ) :
    loadStars P K a A = ∑ r ∈ range (8*K), vertexMass P K a (bucket P K A r) := by
  unfold vertexMass loadStars
  rw [sum_comm (s:=range (8*K))]
  apply sum_congr rfl
  intro b _
  unfold bucket
  simp_rw [sum_biUnion (h.disjoint hp hk _ b)]
  exact (centers_sum P hk b _).symm

end Substars

def appearances (P : Finset ℂ) (A : ℕ → ℂ → Finset ℂ) (b : ℕ) (y : ℂ) :=
  (P.filter fun x => y ∈ A b x).card

theorem appearance_le (h : Substars P K A) (b : ℕ) (y : ℂ) :
    appearances P A b y ≤ (star P K b y).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hx,hy⟩ := mem_filter.mp hx
  exact star_sym hx (h b x hx hy)

theorem appearances_sum (h : Substars P K A) (b : ℕ) (f : ℂ → ℕ) :
    (∑ y ∈ P, appearances P A b y*f y) = ∑ x ∈ P, ∑ y ∈ A b x, f y := by
  calc
    _ = ∑ y ∈ P, ∑ x ∈ P, if y ∈ A b x then f y else 0 := by
      apply sum_congr rfl
      intro y _
      rw [← sum_filter]
      exact (sum_const_nat (fun _ _ => rfl)).symm
    _ = ∑ x ∈ P, ∑ y ∈ P, if y ∈ A b x then f y else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      rw [← sum_filter]
      congr 1
      exact Subset.antisymm (fun _ hy => (mem_filter.mp hy).2)
        (fun _ hy => mem_filter.mpr ⟨h.sub hx hy,hy⟩)

theorem stars_cauchy (h : Substars P K A) (a : ℕ) :
    (selections P a A)^2 ≤ a*P.card*loadStars P K a A := by
  let U := range a ×ˢ P
  let c (e : ℕ × ℂ) := appearances P A e.1 e.2
  have hc : selections P a A = ∑ e ∈ U, c e := by
    unfold U selections
    rw [sum_product]
    apply sum_congr rfl
    intro b _
    simpa [c] using (appearances_sum h b (fun _ => 1)).symm
  have hd : (∑ e ∈ U, c e ^ 2) ≤ loadStars P K a A := by
    unfold U loadStars
    rw [sum_product]
    apply sum_le_sum
    intro b _
    rw [← appearances_sum h b (fun y => (star P K b y).card)]
    exact sum_le_sum (fun y _ => by
      rw [sq]
      exact Nat.mul_le_mul_left _ (appearance_le h b y))
  have h₁ := sum_mul_sq_le_sq_mul_sq U (fun _ => 1) c
  rw [hc]
  apply le_trans _ (Nat.mul_le_mul_left (a*P.card) hd)
  simpa [U] using h₁


end Directions.Wiring.Sectors
