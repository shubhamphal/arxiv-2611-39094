module

public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-!
# Base-Cobase Rigidity of Whirls, Dyadic Quantization, and Basis-Pair Spectra

We resolve Conjecture 6.6, Question 6.4, and Question 6.5 of Jorge L. Ramirez Alfonsin and
Dumitru I. Stamate (Section 6.1 of *Matroid minors: M(K_4), U_{d,2d}, F_7 and F_7^**,
arXiv:2611.39094) on the basis-pair multiplicity invariant `Δ^M_{B₁, B₂}` and base-cobase counts
of finite matroids, wheels `W_r`, and whirls `𝒲_r`.

1. **Finite matroids, minors, Edmonds two-basis criterion, and reduction identities**: We develop
   finite matroids `FinMatroid E` via the basis-exchange properties, duality, restriction, deletion,
   contraction, circuits, cocircuits, circuit-cocircuit orthogonality, the exact multiset-union
   invariant `deltaPair M I₁ I₂`, the base-cobase pair count `bcCount M`, Edmonds' criterion for
   disjoint bases, parallel and series doubling, tight-set factorization, and the exact three-term
   triangle and triad contraction-deletion identity.
2. **Lorentzian minor log-concavity**: By an elementary inductive Hessian and Dirichlet-form proof
   of the Lorentzian signature of directional derivatives of matroid basis polynomials applied to
   `M ⊕ M`, every rank-`r` matroid `M` on `2r` elements and distinct `x, y ∈ E` satisfy
   `4 * Δ(M / x \ y) * Δ(M / y \ x) ≤ Δ(M)^2`, yielding also `2^(r - 1) ≤ Δ(M)` whenever
   `0 < Δ(M)`.
3. **Sub-`2^r` rigidity, Conjecture 6.6, dyadic quantization, and `𝒲_r`-minor detection**: Combining
   self-dual exchange double-counting at ranks `4` and `5`, minor log-concavity and adjacent-spoke
   orthogonality at ranks `r ≥ 6`, and six-case four-fan reconstruction, we classify all simple and
   cosimple rank-`r` block matroids with `Δ(M) < 2^r` (solely `U_{2,4}`, `W_r`, and `𝒲_r`). This
   proves Conjecture 6.6 unconditionally for all `r ≥ 3`, establishes the exact dyadic sub-`2^r`
   spectrum `{2^r - 2^k : 0 ≤ k < r}`, classifies all matroids with `Δ(M) = 2^r - 2`, and yields a
   necessary and sufficient `Δ`-criterion for `𝒲_r`-minors.
4. **Exact basis-pair spectra of wheels and whirls (Questions 6.4 and 6.5)**: Using fan-multigraph
   parallel peeling and rim-arc series reduction, we determine the exact attained sets of values of
   `Δ^{W_r}_{B₁, B₂}` and `Δ^{𝒲_r}_{B₁, B₂}` for every `r ≥ 3` and every `1 ≤ d ≤ r`, refuting the
   shifted-exponent formulas proposed in Question 6.4 (for all `r ≥ 4`) and Question 6.5 (for all
   `r ≥ 3`).
-/

namespace Arxiv261139094
open Finset Function Relation Equiv Matrix Or
open Fintype (card_option card_pos_iff card_bool card_prod card_subtype_compl)
open Real (sqrt sq_sqrt sqrt_nonneg)
open Prod (mk)
open Nat (mod_eq_of_lt mod_lt add_mod_left add_mod_right add_mod_mod mod_add_mod
  mod_self pow_le_pow_right one_le_two_pow succ_ne_zero
  add_one_ne_zero eq_zero_of_not_pos sub_add_cancel le_of_succ_le)

/-! ## Section 1: Finite Matroids, Duality, Minors, Circuits, and Basis-Pair Counts -/

/-- A finite matroid on a finite ground set `E`, presented by its nonempty family of bases
satisfying the basis-exchange property. -/
structure FinMatroid (E : Type*) [DecidableEq E] [Fintype E] where
  /-- The family of bases of the matroid. -/
  bases : Finset (Finset E)
  /-- The matroid possesses at least one basis. -/
  nonempty : bases.Nonempty
  /-- Basis exchange: for bases `B₁, B₂` and `x ∈ B₁ \ B₂`, some `y ∈ B₂ \ B₁` yields a basis
  `insert y (B₁.erase x)`. -/
  exchange : ∀ ⦃B₁ B₂ : Finset E⦄, B₁ ∈ bases → B₂ ∈ bases →
    ∀ ⦃x : E⦄, x ∈ B₁ \ B₂ → ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ bases

/-- A subset `I` is independent in `M` if it is contained in some basis of `M`. -/
def FinMatroid.IsIndep {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (I : Finset E) : Prop :=
  ∃ B ∈ M.bases, I ⊆ B

/-- The finite set of all independent subsets of `M`. -/
def FinMatroid.indepFinset {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Finset (Finset E) :=
  M.bases.biUnion Finset.powerset

/-- The rank of a finite matroid `M`. -/
def FinMatroid.rank {E : Type*} [DecidableEq E] [Fintype E] (M : FinMatroid E) : ℕ :=
  M.bases.sup Finset.card

/-- The rank `r_M(S)` of a subset `S` in `M`, the maximum size of an independent subset of `S`. -/
def FinMatroid.rk {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (S : Finset E) : ℕ :=
  (M.indepFinset.filter (fun I => I ⊆ S)).sup Finset.card

/-- A subset `C` is a circuit of `M` if it is minimal dependent. -/
def FinMatroid.IsCircuit {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (C : Finset E) : Prop :=
  ¬ M.IsIndep C ∧ ∀ x ∈ C, M.IsIndep (C.erase x)

/-- The dual matroid predicate: `B` is a cobasis if `univ \ B` is a basis of `M`. -/
def FinMatroid.dualBases {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Finset (Finset E) :=
  M.bases.image (fun B => Finset.univ \ B)
private theorem js {E : Type*} [DecidableEq E] [Fintype E] (M : FinMatroid E) (B : Finset E) :
   B ∈ M.dualBases ↔ univ \ B ∈ M.bases := by
 simp only [FinMatroid.dualBases, mem_image]; constructor
 · rintro ⟨A, hA, rfl⟩
   have h : univ \ (univ \ A) = A := by
    ext x; simp
   rwa [h]
 · intro h
   refine ⟨univ \ B, h, ?_⟩
   ext x; simp

/-- The cobasis family of a finite matroid is nonempty. -/
theorem dualBases_nonempty {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : M.dualBases.Nonempty :=
 M.nonempty.image _
section
variable {E : Type*} [DecidableEq E] [Fintype E]
private theorem zn {α : Type*} [DecidableEq α] {s t : Finset α}
  (h : s.card < t.card) : ∃ e, e ∈ t \ s := by
 obtain ⟨e, het, hes⟩ := Finset.exists_mem_notMem_of_card_lt_card h
 exact ⟨e, mem_sdiff.2 ⟨het, hes⟩⟩
private theorem jw (M : FinMatroid E) :
  ∀ k : ℕ, ∀ B1 ∈ M.bases, ∀ B2 ∈ M.bases, (B1 \ B2).card = k → B1.card = B2.card
 | 0, B1, hB1, B2, hB2, hk => by
  have hsub : B1 ⊆ B2 := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hk); by_contra hne
  have hlt : B1.card < B2.card := lt_of_le_of_ne (card_le_card hsub) hne; obtain ⟨y, hy⟩ := zn hlt
  obtain ⟨z, hz, _⟩ := M.exchange hB2 hB1 hy; exact (mem_sdiff.1 hz).2 (hsub (mem_sdiff.1 hz).1)
 | k + 1, B1, hB1, B2, hB2, hk => by
  have hne : (B1 \ B2).Nonempty := card_pos.1 (hk ▸ Nat.succ_pos k); obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hB'⟩ := M.exchange hB1 hB2 hx; have hxB1 : x ∈ B1 := (mem_sdiff.1 hx).1
  have hyB1 : y ∉ B1 := (mem_sdiff.1 hy).2; have hyB2 : y ∈ B2 := (mem_sdiff.1 hy).1
  have hyne : y ∉ B1.erase x := fun h => hyB1 (mem_of_mem_erase h)
  have hsd : insert y (B1.erase x) \ B2 = (B1 \ B2).erase x := by
   ext z; simp only [mem_sdiff, mem_insert, mem_erase]; constructor
   · rintro ⟨rfl | ⟨hzx, hz1⟩, hz2⟩
     · exact absurd hyB2 hz2
     · exact ⟨hzx, hz1, hz2⟩
   · rintro ⟨hzx, hz1, hz2⟩
     exact ⟨inr ⟨hzx, hz1⟩, hz2⟩
  have hk' : (insert y (B1.erase x) \ B2).card = k := by
   rw [hsd, card_erase_of_mem hx, hk]; omega
  have w := jw M k _ hB' B2 hB2 hk'; have hcard : (insert y (B1.erase x)).card = B1.card := by
   rw [card_insert_of_notMem hyne, card_erase_of_mem hxB1]
   exact Nat.succ_pred_eq_of_pos (card_pos.2 ⟨x, hxB1⟩)
  omega
private theorem q4 (M : FinMatroid E) {B : Finset E} (hB : B ∈ M.bases) : B.card = M.rank := by
 apply le_antisymm (Finset.le_sup (f := Finset.card) hB)
 apply Finset.sup_le
 intro B' hB'; exact le_of_eq (jw M _ B' hB' B hB rfl)
private theorem pac (M : FinMatroid E) : M.rank ≤ Fintype.card E := by
 obtain ⟨B, hB⟩ := M.nonempty; rw [← q4 M hB]; exact B.card_le_univ
end

/-- The cobasis family of a finite matroid satisfies the basis-exchange property. -/
theorem dualBases_exchange {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) ⦃B₁ B₂ : Finset E⦄ (hB₁ : B₁ ∈ M.dualBases) (hB₂ : B₂ ∈ M.dualBases)
    ⦃x : E⦄ (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ M.dualBases := by
 have h₁ : univ \ B₁ ∈ M.bases := (js M B₁).mp hB₁
 have h₂ : univ \ B₂ ∈ M.bases := (js M B₂).mp hB₂; have c : x ∈ B₁ := (mem_sdiff.1 hx).1
 have h9 : x ∉ B₂ := (mem_sdiff.1 hx).2; have hx' : x ∈ (univ \ B₂) \ (univ \ B₁) := by
   simp [c, h9]
 have o : ∀ k : ℕ, ∀ A ∈ M.bases, x ∈ A → (A \ (univ \ B₁)).card = k + 1 →
     ∃ y ∈ (univ \ B₁) \ A, insert x ((univ \ B₁).erase y) ∈ M.bases := by
   intro k
   induction k with
   | zero =>
     intro A hA hxA hk; have h0 : A \ (univ \ B₁) = {x} := by
       apply eq_singleton_iff_unique_mem.2
       refine ⟨mem_sdiff.2 ⟨hxA, by simp [c]⟩, fun z hz => ?_⟩
       by_contra hzx; have h2 : 1 < (A \ (univ \ B₁)).card :=
         one_lt_card.2 ⟨z, hz, x, mem_sdiff.2 ⟨hxA, by simp [c]⟩, hzx⟩
       omega
     have h3 : A.card = (univ \ B₁).card := jw M _ A hA _ h₁ rfl
     have h5 : ((univ \ B₁) \ A).card = 1 := by
       have h1 := card_sdiff_add_card_inter A (univ \ B₁)
       have h2 := card_sdiff_add_card_inter (univ \ B₁) A; rw [inter_comm] at h2; omega
     obtain ⟨y, q⟩ := card_eq_one.1 h5; have hy : y ∈ (univ \ B₁) \ A := q ▸ mem_singleton_self y
     refine ⟨y, hy, ?_⟩
     suffices heq : insert x ((univ \ B₁).erase y) = A by rwa [heq]
     ext z; simp only [mem_insert, mem_erase]; constructor
     · rintro (rfl | ⟨hzy, l⟩)
       · exact hxA
       · by_contra hzA
         have : z ∈ (univ \ B₁) \ A := mem_sdiff.2 ⟨l, hzA⟩; rw [q, mem_singleton] at this
         exact hzy this
     · intro hzA
       by_cases l : z ∈ univ \ B₁
       · right
         refine ⟨fun hzy => (mem_sdiff.1 hy).2 (hzy ▸ hzA), l⟩
       · left
         have : z ∈ A \ (univ \ B₁) := mem_sdiff.2 ⟨hzA, l⟩; rwa [h0, mem_singleton] at this
   | succ k ih =>
     intro A hA hxA hk; have hf : 1 < (A \ (univ \ B₁)).card := by omega
     obtain ⟨z, hz, hzx⟩ : ∃ z ∈ A \ (univ \ B₁), z ≠ x := by
       obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hf; by_cases h8 : a = x
       · exact ⟨b, hb, fun hi => hab (h8.trans hi.symm)⟩
       · exact ⟨a, ha, h8⟩
     obtain ⟨w, hw, hA'⟩ := M.exchange hA h₁ hz; have hxA' : x ∈ insert w (A.erase z) :=
       mem_insert_of_mem (mem_erase.2 ⟨hzx.symm, hxA⟩)
     have hsd' : insert w (A.erase z) \ (univ \ B₁) = (A \ (univ \ B₁)).erase z := by
       ext u; simp only [mem_sdiff, mem_insert, mem_erase]; constructor
       · rintro ⟨rfl | ⟨huz, huA⟩, hu⟩
         · exact absurd (mem_sdiff.1 (mem_sdiff.1 hw).1) hu
         · exact ⟨huz, huA, hu⟩
       · rintro ⟨huz, huA, hu⟩
         exact ⟨inr ⟨huz, huA⟩, hu⟩
     have hk' : (insert w (A.erase z) \ (univ \ B₁)).card = k + 1 := by
       rw [hsd', card_erase_of_mem hz, hk]; omega
     obtain ⟨y, hy, h7⟩ := ih _ hA' hxA' hk'; refine ⟨y, ?_, h7⟩
     refine mem_sdiff.2 ⟨(mem_sdiff.1 hy).1, fun hj => ?_⟩
     apply (mem_sdiff.1 hy).2
     apply mem_insert_of_mem
     refine mem_erase.2 ⟨?_, hj⟩
     intro hl; exact (mem_sdiff.1 hz).2 (hl ▸ (mem_sdiff.1 hy).1)
 have hpos : 0 < ((univ \ B₂) \ (univ \ B₁)).card := card_pos.2 ⟨x, hx'⟩
 obtain ⟨y, hy, hB'⟩ := o (((univ \ B₂) \ (univ \ B₁)).card - 1)
   (univ \ B₂) h₂ (mem_sdiff.1 hx').1 (by omega)
 have h6 : y ∈ B₂ := by
   have hg : y ∉ univ \ B₂ := (mem_sdiff.1 hy).2; simpa using hg
 have t : y ∉ B₁ := by
   have hh : y ∈ univ \ B₁ := (mem_sdiff.1 hy).1; simpa using hh
 refine ⟨y, mem_sdiff.2 ⟨h6, t⟩, (js M _).2 ?_⟩
 convert hB' using 1
 ext z; simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_erase]; by_cases hzx : z = x
 · subst hzx
   have hxy : z ≠ y := fun h => t (h ▸ c)
   simp [c, hxy]
 · by_cases hzy : z = y
   · subst hzy
     simp [t, hzx]
   · simp [hzx, hzy]

/-- The dual matroid `M^*` on `E`, whose bases are complements of bases of `M`. -/
def FinMatroid.dual {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : FinMatroid E where
  bases := M.dualBases
  nonempty := dualBases_nonempty M
  exchange := dualBases_exchange M

/-- A subset `C` is a cocircuit of `M` if it is a circuit of `M^*`. -/
def FinMatroid.IsCocircuit {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (C : Finset E) : Prop :=
  M.dual.IsCircuit C

/-- A matroid is simple if every circuit has cardinality at least `3`. -/
def FinMatroid.IsSimple {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Prop :=
  ∀ C : Finset E, M.IsCircuit C → 3 ≤ C.card

/-- A matroid is cosimple if every cocircuit has cardinality at least `3`. -/
def FinMatroid.IsCosimple {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Prop :=
  ∀ C : Finset E, M.IsCocircuit C → 3 ≤ C.card

/-- A matroid has girth at least `4` if every circuit has cardinality at least `4`. -/
def FinMatroid.HasGirthFour {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Prop :=
  ∀ C : Finset E, M.IsCircuit C → 4 ≤ C.card

/-- A matroid has cogirth at least `4` if every cocircuit has cardinality at least `4`. -/
def FinMatroid.HasCogirthFour {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Prop :=
  ∀ C : Finset E, M.IsCocircuit C → 4 ≤ C.card

/-- Two finite matroids are isomorphic if a bijection between their ground sets identifies their
basis families. -/
def IsMatroidIso {E₁ E₂ : Type*} [DecidableEq E₁] [Fintype E₁] [DecidableEq E₂] [Fintype E₂]
    (M₁ : FinMatroid E₁) (M₂ : FinMatroid E₂) : Prop :=
  ∃ φ : E₁ ≃ E₂, ∀ B : Finset E₁, B ∈ M₁.bases ↔ B.map φ.toEmbedding ∈ M₂.bases

/-- The family of base-cobase sets of `M`: bases `B` whose complement `univ \ B` is also a basis. -/
def FinMatroid.baseCobase {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Finset (Finset E) :=
  M.bases.filter (fun B => Finset.univ \ B ∈ M.bases)

/-- The number `Δ(M)` of unordered complementary basis pairs `{B, E \ B}` of `M`. -/
def FinMatroid.bcCount {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : ℕ :=
  (M.baseCobase.image (fun B => s(B, Finset.univ \ B))).card

/-- The basis-pair (and independent-set-pair) multiplicity invariant `Δ^M_{I₁, I₂}` of
Ramirez Alfonsin and Stamate: the number of unordered equicardinal independent pairs `{J₁, J₂}`
with the same multiset union as `{I₁, I₂}`. -/
def deltaPair {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (I₁ I₂ : Finset E) : ℕ :=
  (((M.indepFinset ×ˢ M.indepFinset).filter (fun p =>
    p.1.card = p.2.card ∧ p.1.val + p.2.val = I₁.val + I₂.val)).image
      (fun p => s(p.1, p.2))).card

/-- For distinct elements `x, y ∈ E`, the base-cobase pair count `Δ((M / x) \ y)` of the
single-element contraction-deletion minor, equal to the number of unordered partitions
`E \ {x, y} = A ⊔ D` such that both `A ∪ {x}` and `D ∪ {x}` are bases of `M`. -/
def FinMatroid.cdMinorCount {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (x y : E) : ℕ :=
  let rem := (Finset.univ.erase x).erase y
  (((rem.powerset.filter (fun A =>
    insert x A ∈ M.bases ∧ insert x (rem \ A) ∈ M.bases)).image
      (fun A => s(A, rem \ A)))).card
section
variable {E : Type*} [DecidableEq E] [Fintype E]
private theorem q9 (M : FinMatroid E) (B : Finset E) : B ∈ M.dual.bases ↔ univ \ B ∈ M.bases :=
 js M B
private theorem g2 (M : FinMatroid E) : M.dual.dual = M := by
 cases M with
 | mk bases nonempty exchange =>
  simp only [FinMatroid.dual, FinMatroid.mk.injEq]
  ext B; rw [js, js]; have h : univ \ (univ \ B) = B := by ext x; simp
  rw [h]
private theorem zj (M : FinMatroid E) (h : M.IsSimple) : M.dual.IsCosimple := by
 intro K hK; rw [FinMatroid.IsCocircuit, g2] at hK; exact h K hK
private theorem cz (M : FinMatroid E) (h : M.HasGirthFour) : M.dual.HasCogirthFour := by
 intro K hK; rw [FinMatroid.IsCocircuit, g2] at hK; exact h K hK
private theorem gq {E1 E2 : Type*} [DecidableEq E1] [Fintype E1]
  [DecidableEq E2] [Fintype E2] (φ : E1 ≃ E2) (B : Finset E1) :
  (univ \ B).map φ.toEmbedding = univ \ B.map φ.toEmbedding := by
 ext z; simp only [mem_map, mem_sdiff, mem_univ, true_and, coe_toEmbedding]
 exact ⟨fun ⟨a, ha, he⟩ ⟨b, hb, hb'⟩ => ha (φ.injective (he.trans hb'.symm) ▸ hb),
   fun hn => ⟨φ.symm z, fun h => hn ⟨φ.symm z, h, φ.apply_symm_apply z⟩, φ.apply_symm_apply z⟩⟩
private theorem gx (M : FinMatroid E) : M.dual.rank = Fintype.card E - M.rank := by
 obtain ⟨B, hB⟩ := M.nonempty; have w : univ \ B ∈ M.dual.bases := by
  rw [q9]; have h : univ \ (univ \ B) = B := by ext x; simp
  rwa [h]
 rw [← q4 M.dual w, ← q4 M hB, card_sdiff_of_subset (subset_univ B), card_univ]
private theorem qb (M : FinMatroid E) (I : Finset E) : I ∈ M.indepFinset ↔ M.IsIndep I := by
 simp [FinMatroid.indepFinset, FinMatroid.IsIndep]
private theorem zz (M : FinMatroid E) : M.IsIndep ∅ := by
 obtain ⟨B, hB⟩ := M.nonempty; exact ⟨B, hB, empty_subset B⟩
private theorem zm (M : FinMatroid E) {I J : Finset E} (hJ : M.IsIndep J) (w : I ⊆ J) :
  M.IsIndep I := by
 obtain ⟨B, hB, hJB⟩ := hJ; exact ⟨B, hB, w.trans hJB⟩
private theorem jh (M : FinMatroid E) {I : Finset E} (hI : M.IsIndep I) : I.card ≤ M.rank := by
 obtain ⟨B, hB, hIB⟩ := hI; rw [← q4 M hB]; exact card_le_card hIB
private theorem q6 (M : FinMatroid E) (B : Finset E) :
   B ∈ M.bases ↔ M.IsIndep B ∧ B.card = M.rank := by
 constructor
 · intro hB
   exact ⟨⟨B, hB, Subset.rfl⟩, q4 M hB⟩
 · rintro ⟨⟨B', hB', hBB'⟩, hcard⟩
   have w : B = B' := eq_of_subset_of_card_le hBB' (by rw [hcard, q4 M hB'])
   rwa [w]
private theorem pa2 (M : FinMatroid E) {I J : Finset E} (hI : M.IsIndep I) (hJ : M.IsIndep J)
  (h7 : I.card < J.card) :
  ∃ e ∈ J \ I, M.IsIndep (insert e I) := by
 obtain ⟨B1, hB1, h3⟩ := hI; obtain ⟨B2, hB2, t⟩ := hJ
 have w : ∀ k : ℕ, ∀ A ∈ M.bases, I ⊆ A → (B2 \ A).card = k →
   ∃ e ∈ J \ I, M.IsIndep (insert e I) := by
  intro k
  induction k with
  | zero =>
   intro A hA hIA hk; have h8 : B2 ⊆ A := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hk)
   obtain ⟨e, he⟩ := zn h7; exact ⟨e, he, A, hA,
     insert_subset_iff.2 ⟨h8 (t (mem_sdiff.1 he).1), hIA⟩⟩
  | succ k ih =>
   intro A hA hIA hk; by_cases o : ((A \ I) ∩ J).Nonempty
   · obtain ⟨e, he⟩ := o
     have l := (mem_inter.1 he).1; have h9 := (mem_inter.1 he).2
     refine ⟨e, mem_sdiff.2 ⟨h9, (mem_sdiff.1 l).2⟩, A, hA,
      insert_subset_iff.2 ⟨(mem_sdiff.1 l).1, hIA⟩⟩
   · have ha : ((A \ I) \ B2).Nonempty := by
      by_contra q; have h2 : A \ I ⊆ B2 \ J := by
        intro z hz; have c : z ∈ B2 := (sdiff_eq_empty_iff_subset.1
         (Finset.not_nonempty_iff_eq_empty.1 q)) hz
        exact mem_sdiff.2 ⟨c, fun hf => o ⟨z, mem_inter.2 ⟨hz, hf⟩⟩⟩
      have hc := card_le_card h2; rw [card_sdiff_of_subset hIA, card_sdiff_of_subset t,
        jw M _ A hA B2 hB2 rfl] at hc
      have hg : J.card ≤ B2.card := card_le_card t; omega
     obtain ⟨x, hx⟩ := ha; have h0 : x ∈ A \ I := (mem_sdiff.1 hx).1
     have h1 : x ∉ B2 := (mem_sdiff.1 hx).2; obtain ⟨y, hy, hA'⟩ := M.exchange hA hB2
      (mem_sdiff.2 ⟨(mem_sdiff.1 h0).1, h1⟩)
     have hIA' : I ⊆ insert y (A.erase x) := fun z hz => mem_insert_of_mem
        (mem_erase.2 ⟨fun h5 => (mem_sdiff.1 h0).2 (h5 ▸ hz), hIA hz⟩)
     have hb : B2 \ insert y (A.erase x) = (B2 \ A).erase y := by
      ext z; simp only [mem_sdiff, mem_insert, mem_erase, not_or, not_and]; constructor
      · rintro ⟨c, hzy, h5⟩
        exact ⟨hzy, c, fun h6 => h5 (fun h => h1 (h ▸ c)) h6⟩
      · rintro ⟨hzy, c, h6⟩
        exact ⟨c, hzy, fun _ => h6⟩
     exact ih _ hA' hIA' (by rw [hb, card_erase_of_mem hy]; omega)
 exact w _ B1 hB1 h3 rfl
private theorem qd (M : FinMatroid E) {I S : Finset E} (hI : M.IsIndep I) (t : I ⊆ S) :
  ∃ J : Finset E, I ⊆ J ∧ J ⊆ S ∧ M.IsIndep J ∧ J.card = M.rk S := by
 have w : ∀ k : ℕ, ∀ A : Finset E, I ⊆ A → A ⊆ S → M.IsIndep A → M.rk S - A.card = k →
   ∃ J : Finset E, I ⊆ J ∧ J ⊆ S ∧ M.IsIndep J ∧ J.card = M.rk S := by
  intro k
  induction k with
  | zero =>
   intro A hIA hAS hAi hk; have h2 : A.card ≤ M.rk S := Finset.le_sup (f := Finset.card)
    (mem_filter.2 ⟨(qb M A).2 hAi, hAS⟩)
   exact ⟨A, hIA, hAS, hAi, by omega⟩
  | succ k ih =>
   intro A hIA hAS hAi hk; have h3 : A.card < M.rk S := by omega
   have c : (M.indepFinset.filter (fun K => K ⊆ S)).Nonempty :=
    ⟨A, mem_filter.2 ⟨(qb M A).2 hAi, hAS⟩⟩
   obtain ⟨K, hKm, hKc⟩ := Finset.exists_mem_eq_sup (M.indepFinset.filter (fun K => K ⊆ S))
    c Finset.card
   have o : M.IsIndep K := (qb M K).1 (mem_filter.1 hKm).1; have l : K ⊆ S := (mem_filter.1 hKm).2
   have q : A.card < K.card := by
    change M.rk S = K.card at hKc; omega
   obtain ⟨e, he, hAe⟩ := pa2 M hAi o q; have h0 : e ∉ A := (mem_sdiff.1 he).2
   have h1 : e ∈ S := l (mem_sdiff.1 he).1; exact ih (insert e A) (hIA.trans (subset_insert e A))
    (insert_subset_iff.2 ⟨h1, hAS⟩) hAe
    (by rw [card_insert_of_notMem h0]; omega)
 exact w (M.rk S - I.card) I Subset.rfl t hI rfl
private theorem zw (M : FinMatroid E) {S T : Finset E} (w : S ⊆ T) : M.rk S ≤ M.rk T := by
 apply Finset.sup_mono
 intro I hI; exact mem_filter.2 ⟨(mem_filter.1 hI).1, (mem_filter.1 hI).2.trans w⟩
private theorem kz (M : FinMatroid E) (S : Finset E) : M.rk S ≤ S.card :=
 Finset.sup_le (fun _ hI => card_le_card (mem_filter.1 hI).2)
private theorem z6 (M : FinMatroid E) (S : Finset E) : M.rk S ≤ M.rank := Finset.sup_le (fun _ hI =>
  jh M ((qb M _).1 (mem_filter.1 hI).1))
private theorem paw (M : FinMatroid E) : M.rk ∅ = 0 := Nat.eq_zero_of_le_zero (kz M ∅)
private theorem pat (M : FinMatroid E) : M.rk univ = M.rank := by
 obtain ⟨B, hB⟩ := M.nonempty; apply le_antisymm (z6 M _); rw [← q4 M hB]
 exact Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨(qb M B).2 ⟨B, hB, Subset.rfl⟩,
   subset_univ B⟩)
private theorem q3 (M : FinMatroid E) (I : Finset E) : M.IsIndep I ↔ M.rk I = I.card := by
 constructor
 · intro hI
   exact le_antisymm (kz M I) (Finset.le_sup (f := Finset.card)
    (mem_filter.2 ⟨(qb M I).2 hI, Subset.rfl⟩))
 · intro h
   obtain ⟨J, _, hJI, hJi, hJc⟩ := qd M (zz M) (empty_subset I)
   have w : J = I := eq_of_subset_of_card_le hJI (by omega)
   rwa [← w]
private theorem fv (M : FinMatroid E) (S T : Finset E) :
  M.rk (S ∪ T) + M.rk (S ∩ T) ≤ M.rk S + M.rk T := by
 obtain ⟨I, _, w, hIi, hIc⟩ := qd M (zz M) (empty_subset (S ∩ T)); obtain ⟨J, hIJ, c, hJi, hJc⟩ :=
  qd M hIi (w.trans inter_subset_union)
 have l : (J ∩ S).card ≤ M.rk S := Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨(qb M _).2
    (zm M hJi inter_subset_left), inter_subset_right⟩)
 have h0 : (J ∩ T).card ≤ M.rk T := Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨(qb M _).2
    (zm M hJi inter_subset_left), inter_subset_right⟩)
 have q : J ∩ S ∪ J ∩ T = J := by
  ext x; simp only [mem_union, mem_inter]; constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases mem_union.1 (c hx) with hxS | hxT
    · exact inl ⟨hx, hxS⟩
    · exact inr ⟨hx, hxT⟩
 have t : I ⊆ (J ∩ S) ∩ (J ∩ T) := fun x hx => mem_inter.2
    ⟨mem_inter.2 ⟨hIJ hx, (mem_inter.1 (w hx)).1⟩, mem_inter.2 ⟨hIJ hx, (mem_inter.1 (w hx)).2⟩⟩
 have o := card_union_add_card_inter (J ∩ S) (J ∩ T); have h1 := card_le_card t; rw [q] at o; omega
private theorem z3 (M : FinMatroid E) {C S : Finset E} (hC : M.IsCircuit C) {e : E}
  (w : e ∈ C) (q : C.erase e ⊆ S) : M.rk (insert e S) = M.rk S := by
 apply le_antisymm _ (zw M (subset_insert e S))
 by_contra l; have h0 : M.rk S < M.rk (insert e S) := by omega
 have h1 := fv M S C; have t : M.rk (C.erase e) = (C.erase e).card := (q3 M _).1 (hC.2 e w)
 have c : M.rk C = (C.erase e).card := by
  apply le_antisymm _ (t ▸ zw M (erase_subset e C))
  have h6 := kz M C; have h7 : M.rk C ≠ C.card := fun h => hC.1 ((q3 M C).2 h)
  have h8 := card_erase_add_one w; omega
 have o : C.erase e ⊆ S ∩ C := Finset.subset_inter q (erase_subset e C)
 have h2 : M.rk C ≤ M.rk (S ∩ C) := by rw [c, ← t]; exact zw M o
 have h3 : insert e S = S ∪ {e} := by ext z; simp
 have h4 : insert e S ⊆ S ∪ C := fun z hz => by
  rcases mem_insert.1 hz with rfl | hzS
  · exact mem_union_right _ w
  · exact mem_union_left _ hzS
 have h5 := zw M h4; omega
private theorem cc (M : FinMatroid E) (S : Finset E) :
   M.dual.rk S + M.rank = S.card + M.rk (univ \ S) := by
 apply le_antisymm
 · obtain ⟨I, _, hIS, hIi, hIc⟩ := qd M.dual (zz M.dual) (empty_subset S)
   obtain ⟨Bd, hBd, t⟩ := hIi; have hB : univ \ Bd ∈ M.bases := (q9 M Bd).1 hBd
   have w : (univ \ Bd) ∩ (univ \ S) ⊆ univ \ S := inter_subset_right
   have q : M.IsIndep ((univ \ Bd) ∩ (univ \ S)) := ⟨univ \ Bd, hB, inter_subset_left⟩
   have hle : ((univ \ Bd) ∩ (univ \ S)).card ≤ M.rk (univ \ S) := Finset.le_sup (f := Finset.card)
     (mem_filter.2 ⟨(qb M _).2 q, w⟩)
   have hBc : (univ \ Bd).card = M.rank := q4 M hB
   have l : ((univ \ Bd) ∩ S).card ≤ (S \ I).card := card_le_card (fun z hz => by
    have h0 := (mem_inter.1 hz).1; have hzS := (mem_inter.1 hz).2
    refine mem_sdiff.2 ⟨hzS, fun h5 => (mem_sdiff.1 h0).2 (t h5)⟩)
   have c : ((univ \ Bd) ∩ S).card + ((univ \ Bd) ∩ (univ \ S)).card = (univ \ Bd).card := by
    rw [← card_union_of_disjoint (disjoint_left.2 (fun z h1 h2 =>
     (mem_sdiff.1 (mem_inter.1 h2).2).2 (mem_inter.1 h1).2))]
    congr 1; ext z; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
    by_cases hzS : z ∈ S <;> simp [hzS]
   have h6 := card_sdiff_add_card_eq_card hIS; omega
 · obtain ⟨I, _, hIS, hIi, hIc⟩ := qd M (zz M) (empty_subset (univ \ S))
   obtain ⟨B, hB, hIB⟩ := hIi; have hBd : univ \ B ∈ M.dual.bases := by
    rw [q9]; convert hB; ext z; simp
   have hle : ((univ \ B) ∩ S).card ≤ M.dual.rk S := Finset.le_sup (f := Finset.card) (mem_filter.2
     ⟨(qb M.dual _).2 ⟨univ \ B, hBd, inter_subset_left⟩, inter_subset_right⟩)
   have hBc : B.card = M.rank := q4 M hB; have o : I.card ≤ (B ∩ (univ \ S)).card :=
    card_le_card (Finset.subset_inter hIB hIS)
   have h7 : (B ∩ S).card + ((univ \ B) ∩ S).card = S.card := by
    rw [← card_union_of_disjoint (disjoint_left.2 (fun z h1 h2 =>
     (mem_sdiff.1 (mem_inter.1 h2).1).2 (mem_inter.1 h1).1))]
    congr 1; ext z; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
    by_cases h3 : z ∈ B <;> simp [h3]
   have h8 : (B ∩ S).card + (B ∩ (univ \ S)).card = B.card := by
    rw [← card_union_of_disjoint (disjoint_left.2 (fun z h1 h2 =>
     (mem_sdiff.1 (mem_inter.1 h2).2).2 (mem_inter.1 h1).2))]
    congr 1; ext z; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
    by_cases hzS : z ∈ S <;> simp [hzS]
   omega
private theorem zg (M : FinMatroid E) {D : Finset E} (hD : ¬ M.IsIndep D) :
  ∃ C ⊆ D, M.IsCircuit C := by
 have q : ∀ k : ℕ, ∀ A : Finset E, A.card = k → ¬ M.IsIndep A → ∃ C ⊆ A, M.IsCircuit C := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
   intro A hk hA; by_cases w : ∀ x ∈ A, M.IsIndep (A.erase x)
   · exact ⟨A, Subset.rfl, hA, w⟩
   · have t : ∃ x ∈ A, ¬ M.IsIndep (A.erase x) := by
      by_contra c; exact w (fun x hx => of_not_not (fun hn => c ⟨x, hx, hn⟩))
     obtain ⟨x, hx, hAx⟩ := t
     have o : (A.erase x).card < k := by rw [← hk]; exact Finset.card_erase_lt_of_mem hx
     obtain ⟨C, hCA, hCc⟩ := ih _ o (A.erase x) rfl hAx
     exact ⟨C, hCA.trans (erase_subset x A), hCc⟩
 exact q D.card D rfl hD
private theorem ky (M : FinMatroid E) {C : Finset E} (hC : M.IsCircuit C) : C.Nonempty := by
 by_contra h; rw [Finset.not_nonempty_iff_eq_empty.1 h] at hC; exact hC.1 (zz M)
private theorem fi
  (M : FinMatroid E) {C1 C2 : Finset E} (h1 : M.IsCircuit C1) (h2 : M.IsCircuit C2) :
  ¬ (C1 ⊂ C2) := by
 intro q; obtain ⟨x, hx2, hx1⟩ := exists_of_ssubset q; have w : C1 ⊆ C2.erase x := fun z hz =>
  mem_erase.2 ⟨fun t => hx1 (t ▸ hz), q.1 hz⟩
 exact h1.1 (zm M (h2.2 x hx2) w)
private theorem pan
  (M : FinMatroid E) {C1 C2 : Finset E} (h₁ : M.IsCircuit C1) (h₂ : M.IsCircuit C2)
  (h8 : C1 ≠ C2) {e : E} (he : e ∈ C1 ∩ C2) :
  ∃ C ⊆ (C1 ∪ C2).erase e, M.IsCircuit C := by
 apply zg M
 intro h5; have q : e ∈ C1 := (mem_inter.1 he).1; have t : e ∈ C2 := (mem_inter.1 he).2
 have c : M.rk ((C1 ∪ C2).erase e) = ((C1 ∪ C2).erase e).card := (q3 M _).1 h5
 have l : M.rk (C1 ∪ C2) = ((C1 ∪ C2).erase e).card := by
  have h0 : insert e ((C1 ∪ C2).erase e) = C1 ∪ C2 := insert_erase (mem_union_left _ q)
  have h6 := z3 M h₁ q (S := (C1 ∪ C2).erase e) (fun z hz => mem_erase.2 ⟨ne_of_mem_erase hz,
    mem_union_left _ (mem_of_mem_erase hz)⟩)
  rw [h0, c] at h6; exact h6
 have h9 : M.rk C1 = C1.card - 1 := by
  have h1 := (q3 M _).1 (h₁.2 e q); have h2 := z3 M h₁ q (Subset.refl (C1.erase e))
  rw [insert_erase q, h1, card_erase_of_mem q] at h2; exact h2
 have ha : M.rk C2 = C2.card - 1 := by
  have h1 := (q3 M _).1 (h₂.2 e t); have h2 := z3 M h₂ t (Subset.refl (C2.erase e))
  rw [insert_erase t, h1, card_erase_of_mem t] at h2; exact h2
 have w : M.IsIndep (C1 ∩ C2) := by
  have hb : C1 ∩ C2 ⊂ C1 := by
   refine Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, fun h => ?_⟩
   have h3 : C1 ⊆ C2 := fun z hz => (mem_inter.1 (h ▸ hz)).2
   exact fi M h₁ h₂ (Finset.ssubset_iff_subset_ne.2 ⟨h3, h8⟩)
  obtain ⟨x, hx1, o⟩ := exists_of_ssubset hb; exact zm M (h₁.2 x hx1) (fun z hz =>
   mem_erase.2 ⟨fun hh => o (hh ▸ hz), (mem_inter.1 hz).1⟩)
 have h7 : M.rk (C1 ∩ C2) = (C1 ∩ C2).card := (q3 M _).1 w; have hi := fv M C1 C2
 have hj := card_union_add_card_inter C1 C2; have hl := card_erase_add_one (mem_union_left C2 q)
 have hf : 1 ≤ C1.card := card_pos.2 ⟨e, q⟩; have hg : 1 ≤ C2.card := card_pos.2 ⟨e, t⟩; omega
private theorem kj (M : FinMatroid E) {C K : Finset E} (hC : M.IsCircuit C) (hK : M.IsCocircuit K) :
  (C ∩ K).card ≠ 1 := by
 intro h1; obtain ⟨e, he⟩ := card_eq_one.1 h1; have t : e ∈ C ∩ K := he ▸ mem_singleton_self e
 have h7 : e ∈ C := (mem_inter.1 t).1; have h2 : e ∈ K := (mem_inter.1 t).2
 have h8 : M.dual.IsIndep (K.erase e) := hK.2 e h2; obtain ⟨Bd, hBd, l⟩ := h8
 have hB : univ \ Bd ∈ M.bases := (q9 M Bd).1 hBd
 have h9 : e ∉ Bd := fun h => hK.1 ⟨Bd, hBd, fun z hz => by
  by_cases hze : z = e
  · exact hze ▸ h
  · exact l (mem_erase.2 ⟨hze, hz⟩)⟩
 have c : Disjoint (C.erase e) (K.erase e) := disjoint_left.2 (fun z h5 hg => by
  have : z ∈ C ∩ K := mem_inter.2 ⟨mem_of_mem_erase h5, mem_of_mem_erase hg⟩
  rw [he, mem_singleton] at this; exact (ne_of_mem_erase h5) this)
 have w : C.erase e ⊆ univ \ (K.erase e) := fun z hz =>
  mem_sdiff.2 ⟨mem_univ z, disjoint_left.1 c hz⟩
 have q : M.IsIndep (C.erase e) := hC.2 e h7; obtain ⟨J, h0, hJS, hJi, hJc⟩ := qd M q w
 have o : M.rk (univ \ (K.erase e)) = M.rank := by
  have hd := cc M (K.erase e); have hh : M.dual.rk (K.erase e) = (K.erase e).card :=
    (q3 M.dual _).1 (hK.2 e h2)
  omega
 have h3 : J ∈ M.bases := (q6 M J).2 ⟨hJi, hJc.trans o⟩
 have ha : e ∉ J := fun h => hC.1 ⟨J, h3, fun z hz => by
  by_cases hze : z = e
  · exact hze ▸ h
  · exact h0 (mem_erase.2 ⟨hze, hz⟩)⟩
 have hb : K ⊆ univ \ J := fun z hz => by
  refine mem_sdiff.2 ⟨mem_univ z, fun h6 => ?_⟩
  by_cases hze : z = e
  · exact ha (hze ▸ h6)
  · exact (mem_sdiff.1 (hJS h6)).2 (mem_erase.2 ⟨hze, hz⟩)
 have hf : univ \ J ∈ M.dual.bases := by
  rw [q9]; convert h3; ext z; simp
 exact hK.1 ⟨univ \ J, hf, hb⟩
private theorem jg (M : FinMatroid E) {B : Finset E} (hB : B ∈ M.bases) {y : E} (hy : y ∉ B) :
   ∃ C : Finset E, M.IsCircuit C ∧ y ∈ C ∧ C ⊆ insert y B ∧
    ∀ x ∈ B, x ∈ C ↔ insert y (B.erase x) ∈ M.bases := by
 have w : ¬ M.IsIndep (insert y B) := by
   intro h; have hc := jh M h; rw [card_insert_of_notMem hy, q4 M hB] at hc; omega
 obtain ⟨C, hCB, hCc⟩ := zg M w; have o : y ∈ C := by
   by_contra l; have hsub : C ⊆ B := fun z hz => by
    rcases mem_insert.1 (hCB hz) with rfl | hzB
    · exact absurd hz l
    · exact hzB
   exact hCc.1 ⟨B, hB, hsub⟩
 refine ⟨C, hCc, o, hCB, fun x c => ?_⟩
 have hxy : x ≠ y := fun h => hy (h ▸ c)
 have q : y ∉ B.erase x := fun h => hy (mem_of_mem_erase h)
 have hcard : (insert y (B.erase x)).card = M.rank := by
   rw [card_insert_of_notMem q, card_erase_of_mem c, q4 M hB]
   exact Nat.succ_pred_eq_of_pos (by rw [← q4 M hB]; exact card_pos.2 ⟨x, c⟩)
 constructor
 · intro hxC
   rw [q6]; refine ⟨?_, hcard⟩; rw [q3, hcard]
   have hsub : C.erase x ⊆ insert y (B.erase x) := fun z hz => by
    have hzx := ne_of_mem_erase hz; rcases mem_insert.1 (hCB (mem_of_mem_erase hz)) with rfl | hzB
    · exact mem_insert_self z _
    · exact mem_insert_of_mem (mem_erase.2 ⟨hzx, hzB⟩)
   have h0 := z3 M hCc hxC hsub; have t : B ⊆ insert x (insert y (B.erase x)) := fun z hz => by
    rcases eq_or_ne z x with rfl | hzx
    · exact mem_insert_self z _
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨hzx, hz⟩))
   apply le_antisymm (z6 M _)
   rw [← h0]
   calc
    M.rank = B.card := (q4 M hB).symm
    _ = M.rk B := ((q3 M B).1 ⟨B, hB, Subset.rfl⟩).symm
    _ ≤ M.rk (insert x (insert y (B.erase x))) := zw M t
 · intro hB'
   by_contra hxC; have hsub : C ⊆ insert y (B.erase x) := fun z hz => by
    rcases mem_insert.1 (hCB hz) with rfl | hzB
    · exact mem_insert_self z _
    · exact mem_insert_of_mem (mem_erase.2 ⟨fun hzx => hxC (hzx ▸ hz), hzB⟩)
   exact hCc.1 ⟨_, hB', hsub⟩
private theorem cr (M : FinMatroid E) {B : Finset E} (hB : B ∈ M.bases) {y : E} (hy : y ∈ B) :
   ∃ K : Finset E, M.IsCocircuit K ∧ y ∈ K ∧ K ⊆ insert y (univ \ B) ∧
     ∀ x ∈ univ \ B, x ∈ K ↔ insert x (B.erase y) ∈ M.bases := by
 have l : univ \ B ∈ M.dual.bases := by
   rw [q9]; convert hB; ext z; simp
 have w : y ∉ univ \ B := by simp [hy]
 obtain ⟨K, hKc, hyK, hKB, t⟩ := jg M.dual l w; refine ⟨K, hKc, hyK, hKB, fun x hx => ?_⟩
 rw [t x hx, q9]; have c : x ∉ B := (mem_sdiff.1 hx).2; have hxy : x ≠ y := fun h => c (h ▸ hy)
 suffices heq : univ \ insert y ((univ \ B).erase x) = insert x (B.erase y) by
   rw [heq]
 ext z; by_cases q : z = x
 · subst q; simp [c, hxy]
 · by_cases o : z = y
   · subst o; simp [hy, q]
   · simp [q, o]
private theorem pa1 (M : FinMatroid E) {B1 B2 : Finset E} (h0 : B1 ∈ M.bases) (h1 : B2 ∈ M.bases)
  {y : E} (hy : y ∈ B2 \ B1) :
  ∃ x ∈ B1 \ B2, insert y (B1.erase x) ∈ M.bases ∧ insert x (B2.erase y) ∈ M.bases := by
 have h2 : y ∉ B1 := (mem_sdiff.1 hy).2; have h3 : y ∈ B2 := (mem_sdiff.1 hy).1
 obtain ⟨C, hCc, hyC, hCB, t⟩ := jg M h0 h2; obtain ⟨K, hKc, hyK, hKB, c⟩ := cr M h1 h3
 have h5 := kj M hCc hKc; have o : y ∈ C ∩ K := mem_inter.2 ⟨hyC, hyK⟩
 have h6 : 1 < (C ∩ K).card := by
  have hpos : 0 < (C ∩ K).card := card_pos.2 ⟨y, o⟩; omega
 obtain ⟨x, hxCK, hxy⟩ : ∃ x ∈ C ∩ K, x ≠ y := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h6; by_cases l : a = y
  · exact ⟨b, hb, fun h7 => hab (l.trans h7.symm)⟩
  · exact ⟨a, ha, l⟩
 have q : x ∈ B1 := by
  rcases mem_insert.1 (hCB (mem_inter.1 hxCK).1) with rfl | h
  · exact absurd rfl hxy
  · exact h
 have w : x ∈ univ \ B2 := by
  rcases mem_insert.1 (hKB (mem_inter.1 hxCK).2) with rfl | h
  · exact absurd rfl hxy
  · exact h
 exact ⟨x, mem_sdiff.2 ⟨q, (mem_sdiff.1 w).2⟩, (t x q).mp (mem_inter.1 hxCK).1,
  (c x w).1 (mem_inter.1 hxCK).2⟩
end

/-! ### Restriction, Contraction, and Single-Element Contraction-Deletion Minors -/

/-- The basis family of the restriction `M|_S` on `{x : E // x ∈ S}`. -/
def FinMatroid.restrictBases {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (S : Finset E) : Finset (Finset {x : E // x ∈ S}) :=
  Finset.univ.powerset.filter (fun B : Finset {x : E // x ∈ S} =>
    B.image Subtype.val ∈ M.indepFinset ∧ B.card = M.rk S)

/-- The restriction basis family on any subset `S` is nonempty. -/
theorem restrictBases_nonempty {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (S : Finset E) : (M.restrictBases S).Nonempty := by
 obtain ⟨J, _, hJS, hJi, hJc⟩ := qd M (zz M) (empty_subset S)
 let B : Finset {x : E // x ∈ S} := univ.filter (fun x => x.1 ∈ J)
 have w : B.image Subtype.val = J := by
  ext z; simp only [B, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
  exact ⟨fun ⟨_, _, hz, rfl⟩ => hz, fun hz => ⟨z, hJS hz, hz, rfl⟩⟩
 have hcard : B.card = J.card := by
  rw [← w, card_image_of_injective _ Subtype.val_injective]
 exact ⟨B, mem_filter.2 ⟨mem_powerset.2 (subset_univ B), (qb M _).2 (w ▸ hJi), hcard.trans hJc⟩⟩

/-- The restriction basis family on any subset `S` satisfies the basis-exchange property. -/
theorem restrictBases_exchange {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (S : Finset E) ⦃B₁ B₂ : Finset {x : E // x ∈ S}⦄
    (hB₁ : B₁ ∈ M.restrictBases S) (hB₂ : B₂ ∈ M.restrictBases S)
    ⦃x : {x : E // x ∈ S}⦄ (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ M.restrictBases S := by
 have h1 := (mem_filter.1 hB₁).2; have h2 := (mem_filter.1 hB₂).2
 have w : x ∈ B₁ := (mem_sdiff.1 hx).1
 have c : ((B₁.erase x).image Subtype.val).card < (B₂.image Subtype.val).card := by
   rw [card_image_of_injective _ Subtype.val_injective,
     card_image_of_injective _ Subtype.val_injective,
     card_erase_of_mem w, h1.2, h2.2]
   exact Nat.pred_lt (ne_of_gt (by rw [← h1.2]; exact card_pos.2 ⟨x, w⟩))
 have o : M.IsIndep ((B₁.erase x).image Subtype.val) := zm M ((qb M _).1 h1.1)
    (Finset.image_subset_image (erase_subset x B₁))
 obtain ⟨e, he, q⟩ := pa2 M o ((qb M _).1 h2.1) c
 obtain ⟨y, hy2, rfl⟩ := mem_image.1 (mem_sdiff.1 he).1; have t : y ∉ B₁.erase x := fun h =>
   (mem_sdiff.1 he).2 (mem_image_of_mem Subtype.val h)
 have l : y ≠ x := fun h => (mem_sdiff.1 hx).2 (h ▸ hy2)
 have h0 : y ∉ B₁ := fun h => t (mem_erase.2 ⟨l, h⟩)
 refine ⟨y, mem_sdiff.2 ⟨hy2, h0⟩, mem_filter.2 ⟨mem_powerset.2 (subset_univ _), ?_, ?_⟩⟩
 · rw [image_insert]
   exact (qb M _).2 q
 · rw [card_insert_of_notMem t, card_erase_of_mem w, h1.2]
   exact Nat.succ_pred_eq_of_pos (by rw [← h1.2]; exact card_pos.2 ⟨x, w⟩)

/-- The restriction `M|_S` of `M` to the subtype `{x : E // x ∈ S}` of a subset `S ⊆ E`. -/
def FinMatroid.restrict {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (S : Finset E) : FinMatroid {x : E // x ∈ S} where
  bases := M.restrictBases S
  nonempty := restrictBases_nonempty M S
  exchange := restrictBases_exchange M S

/-- Transporting a matroid basis family along a bijection preserves basis exchange. -/
theorem mapEquiv_exchange {E₁ E₂ : Type*} [DecidableEq E₁] [Fintype E₁]
    [DecidableEq E₂] (M : FinMatroid E₁) (φ : E₁ ≃ E₂)
    ⦃B₁ B₂ : Finset E₂⦄
    (hB₁ : B₁ ∈ M.bases.image (fun B => B.map φ.toEmbedding))
    (hB₂ : B₂ ∈ M.bases.image (fun B => B.map φ.toEmbedding))
    ⦃x : E₂⦄ (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ M.bases.image (fun B => B.map φ.toEmbedding) := by
 obtain ⟨A1, hA1, rfl⟩ := mem_image.1 hB₁; obtain ⟨A2, hA2, rfl⟩ := mem_image.1 hB₂
 have hx' : φ.symm x ∈ A1 \ A2 := by
   have h1 := (mem_sdiff.1 hx).1; have h2 := (mem_sdiff.1 hx).2; refine mem_sdiff.2 ⟨?_, ?_⟩
   · obtain ⟨a, ha, rfl⟩ := mem_map.1 h1; simpa using ha
   · intro ha; exact h2 (by simpa using mem_map_of_mem φ.toEmbedding ha)
 obtain ⟨b, hb, hA'⟩ := M.exchange hA1 hA2 hx'; refine ⟨φ b, ?_, mem_image.2 ⟨_, hA', ?_⟩⟩
 · refine mem_sdiff.2 ⟨mem_map_of_mem φ.toEmbedding (mem_sdiff.1 hb).1, fun h => ?_⟩
   obtain ⟨a, ha, hab⟩ := mem_map.1 h; exact (mem_sdiff.1 hb).2 (φ.injective hab ▸ ha)
 · ext z
   simp only [mem_map, coe_toEmbedding, mem_insert, mem_erase]; constructor
   · rintro ⟨a, rfl | ⟨ha1, ha2⟩, rfl⟩
     · exact inl rfl
     · refine inr ⟨fun h => ha1 (by rw [← h, φ.symm_apply_apply]), a, ha2, rfl⟩
   · rintro (rfl | ⟨hzx, a, ha, rfl⟩)
     · exact ⟨b, inl rfl, rfl⟩
     · exact ⟨a, inr ⟨fun h => hzx (by rw [h, φ.apply_symm_apply]), ha⟩, rfl⟩

/-- Transport of a finite matroid along a bijection of ground sets. -/
def FinMatroid.mapEquiv {E₁ E₂ : Type*} [DecidableEq E₁] [Fintype E₁]
    [DecidableEq E₂] [Fintype E₂] (M : FinMatroid E₁) (φ : E₁ ≃ E₂) : FinMatroid E₂ where
  bases := M.bases.image (fun B => B.map φ.toEmbedding)
  nonempty := M.nonempty.image _
  exchange := mapEquiv_exchange M φ

/-- The deletion `M \ D = M|_{E \ D}` of a subset `D ⊆ E`, on `{x : E // x ∉ D}`. -/
def FinMatroid.delete {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (D : Finset E) : FinMatroid {x : E // x ∉ D} :=
  (M.restrict (Finset.univ \ D)).mapEquiv
    (Equiv.subtypeEquivRight (fun x : E =>
      Finset.mem_sdiff.trans (and_iff_right (Finset.mem_univ x))))

/-- The contraction `M / C = (M^* \ C)^*` of a subset `C ⊆ E`, on `{x : E // x ∉ C}`. -/
def FinMatroid.contract {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (C : Finset E) : FinMatroid {x : E // x ∉ C} :=
  (M.dual.delete C).dual

/-- The single-element contraction-deletion minor `(M / x) \ y` on `{z : E // z ≠ x ∧ z ≠ y}`. -/
def FinMatroid.cdMinor {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (x y : E) : FinMatroid {z : E // z ≠ x ∧ z ≠ y} :=
  ((M.contract {x}).restrict (Finset.univ.filter (fun z => z.1 ≠ y))).mapEquiv
    { toFun := fun z => ⟨z.1.1, Finset.notMem_singleton.mp z.1.2, (Finset.mem_filter.mp z.2).2⟩
      invFun := fun z => ⟨⟨z.1, Finset.notMem_singleton.mpr z.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2.2⟩⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }

/-- A finite matroid `M` contains `N` as a minor if some contraction of a restriction of `M`
is isomorphic to `N`. -/
def FinMatroid.HasMinor {E F : Type*} [DecidableEq E] [Fintype E] [DecidableEq F] [Fintype F]
    (M : FinMatroid E) (N : FinMatroid F) : Prop :=
  ∃ (S : Finset E) (C : Finset {x : E // x ∈ S}), IsMatroidIso ((M.restrict S).contract C) N
section
variable {E : Type*} [DecidableEq E] [Fintype E]
private theorem qk (M : FinMatroid E) (S : Finset E) (B : Finset {x : E // x ∈ S}) :
  B ∈ (M.restrict S).bases ↔ M.IsIndep (B.image Subtype.val) ∧ B.card = M.rk S := by
 simp only [FinMatroid.restrict, FinMatroid.restrictBases, mem_filter, mem_powerset, qb]
 exact ⟨fun h => h.2, fun h => ⟨fun z _ => Finset.mem_attach S z, h⟩⟩
private theorem f6 (M : FinMatroid E) (S : Finset E) : (M.restrict S).rank = M.rk S := by
 obtain ⟨B, hB⟩ := (M.restrict S).nonempty; rw [← q4 _ hB]; exact ((qk M S B).1 hB).2
private theorem k4 (M : FinMatroid E) (S : Finset E) (I : Finset {x : E // x ∈ S}) :
   (M.restrict S).IsIndep I ↔ M.IsIndep (I.image Subtype.val) := by
 constructor
 · rintro ⟨B, hB, hIB⟩
   exact zm M ((qk M S B).1 hB).1 (Finset.image_subset_image hIB)
 · intro hI
   have q : I.image Subtype.val ⊆ S := fun z hz => by
    obtain ⟨x, _, rfl⟩ := mem_image.1 hz; exact x.2
   obtain ⟨J, hIJ, hJS, hJi, hJc⟩ := qd M hI q
   let B : Finset {x : E // x ∈ S} := univ.filter (fun x => x.1 ∈ J)
   have w : B.image Subtype.val = J := by
    ext z; simp only [B, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨_, _, hz, rfl⟩ => hz, fun hz => ⟨z, hJS hz, hz, rfl⟩⟩
   have t : B.card = M.rk S := by
    rw [← hJc, ← w, card_image_of_injective _ Subtype.val_injective]
   exact ⟨B, (qk M S B).2 ⟨w ▸ hJi, t⟩, fun x hx =>
    mem_filter.2 ⟨mem_univ x, hIJ (mem_image_of_mem Subtype.val hx)⟩⟩
private theorem paf
  (M : FinMatroid E) (S : Finset E) (hM : M.IsSimple) : (M.restrict S).IsSimple := by
 intro C hC; have q : M.IsCircuit (C.image Subtype.val) := by
  refine ⟨fun h => hC.1 ((k4 M S C).2 h), fun z hz => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
  have t : (C.image Subtype.val).erase x.1 = (C.erase x).image Subtype.val := by
   ext w; simp only [mem_erase, mem_image]; constructor
   · rintro ⟨hwx, y, hy, rfl⟩
     exact ⟨y, ⟨fun h => hwx (congrArg Subtype.val h), hy⟩, rfl⟩
   · rintro ⟨y, ⟨hyx, hy⟩, rfl⟩
     exact ⟨fun h => hyx (Subtype.ext h), y, hy, rfl⟩
  rw [t]; exact (k4 M S _).1 (hC.2 x hx)
 have hc := hM _ q; rwa [card_image_of_injective _ Subtype.val_injective] at hc
private theorem kp {E1 E2 : Type*} [DecidableEq E1] [Fintype E1]
   [DecidableEq E2] [Fintype E2] (M : FinMatroid E1) (φ : E1 ≃ E2) (B : Finset E2) :
   B ∈ (M.mapEquiv φ).bases ↔ B.map φ.symm.toEmbedding ∈ M.bases := by
 simp only [FinMatroid.mapEquiv, mem_image]; constructor
 · rintro ⟨A, hA, rfl⟩
   convert hA using 1
   ext x; simp
 · intro h
   refine ⟨B.map φ.symm.toEmbedding, h, ?_⟩
   ext x; simp
private theorem ch (M : FinMatroid E) (D : Finset E) (B : Finset {x : E // x ∉ D}) :
   B ∈ (M.delete D).bases ↔ M.IsIndep (B.image Subtype.val) ∧ B.card = M.rk (univ \ D) := by
 simp only [FinMatroid.delete, kp, qk, card_map]
 suffices heq : (B.map (subtypeEquivRight (fun x : E =>
    mem_sdiff.trans (and_iff_right (mem_univ x)))).symm.toEmbedding).image
     Subtype.val = B.image Subtype.val by rw [heq]
 ext z; simp only [mem_image, mem_map, coe_toEmbedding, Subtype.exists]; constructor
 · rintro ⟨_, _, ⟨w, hw, hwB, hwe⟩, rfl⟩; exact ⟨w, hw, hwB, congrArg Subtype.val hwe⟩
 · rintro ⟨w, hw, hwB, rfl⟩
   exact ⟨w, mem_sdiff.2 ⟨mem_univ w, hw⟩, ⟨w, hw, hwB, rfl⟩, rfl⟩
private theorem g6 (M : FinMatroid E) (C : Finset E) : (M.contract C).rank = M.rank - M.rk C := by
 simp only [FinMatroid.contract, gx]; obtain ⟨B, hB⟩ := (M.dual.delete C).nonempty
 have w : (M.dual.delete C).rank = M.dual.rk (univ \ C) := by
  rw [← q4 _ hB]; exact ((ch M.dual C B).1 hB).2
 rw [w]; have hd := cc M (univ \ C); have q : univ \ (univ \ C) = C := by ext x; simp
 rw [q] at hd; have hcard : Fintype.card {x : E // x ∉ C} = (univ \ C).card := by
  rw [Fintype.card_subtype]
  congr 1; ext x; simp
 have t : M.rk C ≤ M.rank := z6 M C; omega
private theorem ko (M : FinMatroid E) (C : Finset E) (B : Finset {x : E // x ∉ C}) :
   B ∈ (M.contract C).bases ↔
     ∀ I ⊆ C, M.IsIndep I → I.card = M.rk C → B.image Subtype.val ∪ I ∈ M.bases := by
 simp only [FinMatroid.contract, q9, ch]; have h9 : univ \ (univ \ C) = C := by ext x; simp
 have hd := cc M (univ \ C); rw [h9] at hd
 have w : Fintype.card {x : E // x ∉ C} = (univ \ C).card := by
   rw [Fintype.card_subtype]; congr 1; ext x; simp
 have c : (univ \ B).image Subtype.val = (univ \ C) \ B.image Subtype.val := by
   ext z; simp only [mem_image, mem_sdiff, mem_univ, true_and, Subtype.exists]; constructor
   · rintro ⟨_, o, h0, rfl⟩
     exact ⟨o, fun ⟨_, _, h, hg⟩ => h0 (by cases hg; exact h)⟩
   · rintro ⟨o, hno⟩
     exact ⟨z, o, fun h => hno ⟨z, o, h, rfl⟩, rfl⟩
 have q : ∀ I ⊆ C, Disjoint (B.image Subtype.val) I := fun I hIC =>
   disjoint_left.2 (fun z h0 hh => by
     obtain ⟨x, _, rfl⟩ := mem_image.1 h0; exact x.2 (hIC hh))
 have t : (B.image Subtype.val).card = B.card := card_image_of_injective _ Subtype.val_injective
 have h5 : B.image Subtype.val ⊆ univ \ C := fun z hz => by
   obtain ⟨x, _, rfl⟩ := mem_image.1 hz; simp [x.2]
 constructor
 · rintro ⟨⟨Bd, hBd, hsub⟩, hcard⟩ I hIC hIi hIc
   have hA : univ \ Bd ∈ M.bases := (q9 M Bd).1 hBd
   have h2 : univ \ Bd ⊆ B.image Subtype.val ∪ C := fun z hz => by
     by_cases o : z ∈ C
     · exact mem_union_right _ o
     · by_cases h0 : z ∈ B.image Subtype.val
       · exact mem_union_left _ h0
       · exfalso
         apply (mem_sdiff.1 hz).2
         apply hsub
         rw [c]; exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ z, o⟩, h0⟩
   have l : B.card = M.rank - M.rk C := by
     have h1 := card_sdiff_of_subset (subset_univ B); rw [card_univ, w] at h1; have hj := z6 M C
     have hleB : B.card ≤ (univ \ C).card := by rw [← w]; exact B.card_le_univ
     omega
   have hcardBI : (B.image Subtype.val ∪ I).card = M.rank := by
     rw [card_union_of_disjoint (q I hIC), t, l, hIc]; have := z6 M C; omega
   rw [q6, q3]; refine ⟨?_, hcardBI⟩; apply le_antisymm (hcardBI ▸ z6 M _)
   have h6 : M.rank ≤ M.rk (B.image Subtype.val ∪ C) := by
     calc
       M.rank = (univ \ Bd).card := (q4 M hA).symm
       _ = M.rk (univ \ Bd) := ((q3 M _).1 ⟨_, hA, Subset.rfl⟩).symm
       _ ≤ M.rk (B.image Subtype.val ∪ C) := zw M h2
   have h7 : M.rk (B.image Subtype.val ∪ C) ≤ M.rk (B.image Subtype.val ∪ I) := by
     have ha := fv M (B.image Subtype.val ∪ I) C
     have hu : (B.image Subtype.val ∪ I) ∪ C = B.image Subtype.val ∪ C := by
       ext z; simp only [mem_union]; constructor
       · rintro ((h | h) | h)
         · exact inl h
         · exact inr (hIC h)
         · exact inr h
       · rintro (h | h)
         · exact inl (inl h)
         · exact inr h
     have hi : I ⊆ (B.image Subtype.val ∪ I) ∩ C := Finset.subset_inter subset_union_right hIC
     have hl : M.rk C ≤ M.rk ((B.image Subtype.val ∪ I) ∩ C) := by
       rw [← hIc, ← (q3 M I).1 hIi]; exact zw M hi
     rw [hu] at ha; omega
   omega
 · intro h3
   obtain ⟨I, _, hIC, hIi, hIc⟩ := qd M (zz M) (empty_subset C)
   have h8 : B.image Subtype.val ∪ I ∈ M.bases := h3 I hIC hIi hIc; have hcardBI := q4 M h8
   rw [card_union_of_disjoint (q I hIC), t, hIc] at hcardBI
   refine ⟨⟨univ \ (B.image Subtype.val ∪ I), ?_, ?_⟩, ?_⟩
   · rw [q9]; convert h8; ext z; simp
   · rw [c]
     intro z hz; have hb := (mem_sdiff.1 hz).1; have hf := (mem_sdiff.1 hz).2
     refine mem_sdiff.2 ⟨mem_univ z, fun h => ?_⟩
     rcases mem_union.1 h with h | h
     · exact hf h
     · exact (mem_sdiff.1 hb).2 (hIC h)
   · rw [card_sdiff_of_subset (subset_univ B), card_univ, w]
     have hleB : B.card ≤ (univ \ C).card := by rw [← w]; exact B.card_le_univ
     omega
private theorem z7 (M : FinMatroid E) {C I : Finset E} (t : I ⊆ C) (h1 : M.IsIndep I)
  (l : I.card = M.rk C) (B : Finset {x : E // x ∉ C}) :
  B ∈ (M.contract C).bases ↔ B.image Subtype.val ∪ I ∈ M.bases := by
 refine ⟨fun h => (ko M C B).1 h I t h1 l, fun h => ?_⟩
 have hd : ∀ K ⊆ C, Disjoint (B.image Subtype.val) K := fun K h8 =>
  disjoint_left.2 (fun _ he hK => by
   obtain ⟨w, _, rfl⟩ := mem_image.1 he; exact w.2 (h8 hK))
 have h2 : B.card = M.rank - M.rk C := by
  have h3 := q4 M h; rw [card_union_of_disjoint (hd I t),
   card_image_of_injective B Subtype.val_injective, l] at h3; omega
 rw [ko]; intro J o h9 h0; have c : M.rk (B.image Subtype.val ∪ C) = M.rank := le_antisymm (z6 M _)
  (q4 M h ▸ (q3 M _).1 ⟨_, h, Subset.rfl⟩ ▸ zw M (Finset.union_subset_union_right t))
 have h5 := fv M (B.image Subtype.val ∪ J) C
 have hu : (B.image Subtype.val ∪ J) ∪ C = B.image Subtype.val ∪ C := by
  rw [union_assoc, Finset.union_eq_right.2 o]
 have h6 : M.rk ((B.image Subtype.val ∪ J) ∩ C) ≥ J.card := (q3 M J).1 h9 ▸
   zw M (Finset.subset_inter subset_union_right o)
 have h7 : M.rk (B.image Subtype.val ∪ J) ≤ (B.image Subtype.val ∪ J).card := kz M _
 have q : (B.image Subtype.val ∪ J).card = M.rank := by
  rw [card_union_of_disjoint (hd J o), card_image_of_injective B Subtype.val_injective, h2, h0]
  have := z6 M C; omega
 rw [hu, c, ← h0] at h5; exact (q6 M _).2 ⟨(q3 M _).2 (by omega), q⟩
private theorem j9
   (M : FinMatroid E) {C : Finset E} (hC : M.IsIndep C) (I : Finset {x : E // x ∉ C}) :
   (M.contract C).IsIndep I ↔ M.IsIndep (I.image Subtype.val ∪ C) := by
 have l : C.card = M.rk C := ((q3 M C).1 hC).symm; constructor
 · rintro ⟨B, hB, hIB⟩
   have h0 := (ko M C B).1 hB C Subset.rfl hC l
   exact ⟨_, h0, Finset.union_subset_union_left (Finset.image_subset_image hIB)⟩
 · intro h2
   obtain ⟨B, hB, q⟩ := qd M h2 (subset_univ _); have h3 : B ∈ M.bases :=
    (q6 M B).2 ⟨q.2.1, q.2.2.trans (pat M)⟩
   let B' : Finset {x : E // x ∉ C} := univ.filter (fun x => x.1 ∈ B)
   have w : B'.image Subtype.val ∪ C = B := by
    ext z; simp only [B', mem_union, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
    constructor
    · rintro (⟨_, _, o, rfl⟩ | t)
      · exact o
      · exact hB (mem_union_right _ t)
    · intro o
      by_cases t : z ∈ C
      · exact inr t
      · exact inl ⟨z, t, o, rfl⟩
   refine ⟨B', (ko M C B').mpr (fun J h1 _ hJc => ?_), fun x hx => mem_filter.2 ⟨mem_univ x,
      hB (mem_union_left _ (mem_image_of_mem Subtype.val hx))⟩⟩
   have c : J = C := eq_of_subset_of_card_le h1 (by omega)
   rwa [c, w]
private theorem cq
   (M : FinMatroid E) {C : Finset E} (hC : M.IsIndep C) (S : Finset {x : E // x ∉ C}) :
   (M.contract C).rk S + C.card = M.rk (S.image Subtype.val ∪ C) := by
 have w : ∀ I : Finset {x : E // x ∉ C}, Disjoint (I.image Subtype.val) C := fun I =>
   disjoint_left.2 (fun z o hzC => by
    obtain ⟨x, _, rfl⟩ := mem_image.1 o; exact x.2 hzC)
 apply le_antisymm
 · obtain ⟨I, _, hIS, hIi, hIc⟩ := qd (M.contract C) (zz _) (empty_subset S)
   have t : M.IsIndep (I.image Subtype.val ∪ C) := (j9 M hC I).1 hIi
   have hle : (I.image Subtype.val ∪ C).card ≤ M.rk (S.image Subtype.val ∪ C) :=
    Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨(qb M _).2 t,
       Finset.union_subset_union_left (Finset.image_subset_image hIS)⟩)
   rw [card_union_of_disjoint (w I), card_image_of_injective _ Subtype.val_injective, hIc] at hle
   exact hle
 · obtain ⟨J, hCJ, hJS, hJi, hJc⟩ := qd M hC (subset_union_right (s₁ := S.image Subtype.val))
   let I : Finset {x : E // x ∉ C} := S.filter (fun x => x.1 ∈ J)
   have hu : I.image Subtype.val ∪ C = J := by
    ext z; simp only [I, mem_union, mem_image, mem_filter, Subtype.exists]; constructor
    · rintro (⟨_, _, ⟨_, q⟩, rfl⟩ | hzC)
      · exact q
      · exact hCJ hzC
    · intro q
      by_cases hzC : z ∈ C
      · exact inr hzC
      · rcases mem_union.1 (hJS q) with hzS | hzC'
        · obtain ⟨⟨xv, xh⟩, hxS, rfl⟩ := mem_image.1 hzS
          exact inl ⟨xv, xh, ⟨hxS, q⟩, rfl⟩
        · exact inr hzC'
   have c : (M.contract C).IsIndep I := (j9 M hC I).2 (hu ▸ hJi)
   have hle : I.card ≤ (M.contract C).rk S := Finset.le_sup (f := Finset.card)
    (mem_filter.2 ⟨(qb _ _).2 c, filter_subset _ S⟩)
   have hcard : I.card + C.card = J.card := by
    rw [← hu, card_union_of_disjoint (w I), card_image_of_injective _ Subtype.val_injective]
   omega
private theorem cy
  (M : FinMatroid E) (C : Finset E) (hM : M.IsCosimple) : (M.contract C).IsCosimple := by
 intro K hK; simp only [FinMatroid.IsCocircuit, FinMatroid.contract, g2, FinMatroid.delete] at hK
 let φ : {x : E // x ∈ univ \ C} ≃ {x : E // x ∉ C} := subtypeEquivRight (fun x : E =>
   mem_sdiff.trans (and_iff_right (mem_univ x)))
 have hK' : (M.dual.restrict (univ \ C)).IsCircuit (K.map φ.symm.toEmbedding) := by
  refine ⟨fun ⟨B, hB, q⟩ => hK.1 ⟨B.map φ.toEmbedding, mem_image_of_mem _ hB, fun z hz => by
    have := q (mem_map_of_mem φ.symm.toEmbedding hz)
    simpa using mem_map_of_mem φ.toEmbedding this⟩, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hx; obtain ⟨B, hB, q⟩ := hK.2 y hy
  refine ⟨B.map φ.symm.toEmbedding, (kp _ φ B).1 hB, fun z hz => ?_⟩
  have t := ne_of_mem_erase hz; obtain ⟨w, hw, rfl⟩ := mem_map.1 (mem_of_mem_erase hz)
  exact mem_map_of_mem φ.symm.toEmbedding (q (mem_erase.2 ⟨fun h => t (congrArg φ.symm h), hw⟩))
 have hc := paf M.dual (univ \ C) hM _ hK'; simpa using hc
private theorem qr (M : FinMatroid E) {x y : E} (hxy : x ≠ y)
  (hx : M.IsIndep {x}) (hy : ¬ M.IsCocircuit {y})
  (B : Finset {z : E // z ≠ x ∧ z ≠ y}) :
  B ∈ (M.cdMinor x y).bases ↔ insert x (B.image Subtype.val) ∈ M.bases := by
 have q : M.rk (univ.erase y) = M.rank := by
  apply le_antisymm (z6 M _)
  by_contra h6; have hd := cc M {y}; have c : univ \ {y} = univ.erase y := by ext z; simp
  rw [c, card_singleton] at hd; have h0 : ¬ M.dual.IsIndep {y} := by
    rw [q3, card_singleton]; omega
  exact hy ⟨h0, fun z hz => by
    rw [mem_singleton.1 hz, erase_singleton]; exact zz M.dual⟩
 have o : (M.contract {x}).rk (univ.filter (fun z => z.1 ≠ y)) = M.rank - 1 := by
  have h1 := cq M hx (univ.filter (fun z => z.1 ≠ y))
  rw [card_singleton] at h1
  have hu : (univ.filter (fun z : {z : E // z ∉ ({x} : Finset E)} => z.1 ≠ y)).image
      Subtype.val ∪ {x} = univ.erase y := by
    ext z; simp only [mem_union, mem_image, mem_filter, mem_univ, true_and,
      mem_singleton, mem_erase, Subtype.exists]
    constructor
    · rintro (⟨_, _, hzy, rfl⟩ | rfl)
      · exact ⟨hzy, trivial⟩
      · exact ⟨hxy, trivial⟩
    · rintro ⟨hzy, _⟩
      by_cases h5 : z = x
      · exact inr h5
      · exact inl ⟨z, h5, hzy, rfl⟩
  rw [hu, q] at h1; have hpos : 1 ≤ M.rank := by
    have := jh M hx; simpa using this
  omega
 let ψ : {z : {w : E // w ∉ ({x} : Finset E)} //
    z ∈ univ.filter (fun w : {w : E // w ∉ ({x} : Finset E)} => w.1 ≠ y)} ≃
    {z : E // z ≠ x ∧ z ≠ y} :=
  {
    toFun := fun z => ⟨z.1.1, notMem_singleton.1 z.1.2, (mem_filter.1 z.2).2⟩
    invFun := fun z => ⟨⟨z.1, notMem_singleton.2 z.2.1⟩, mem_filter.2 ⟨mem_univ _, z.2.2⟩⟩
    left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ => Subtype.ext rfl }
 change B ∈ (((M.contract {x}).restrict (univ.filter (fun z => z.1 ≠ y))).mapEquiv ψ).bases ↔ _
 simp only [kp, qk, j9 M hx, o, card_map]; have h3 :
    ((B.map ψ.symm.toEmbedding).image Subtype.val).image Subtype.val ∪ ({x} : Finset E) =
    insert x (B.image Subtype.val) := by
  ext z; simp only [ψ, mem_union, mem_image, mem_map, mem_singleton,
    mem_insert, Equiv.coe_fn_symm_mk, coe_toEmbedding, Subtype.exists]
  constructor
  · rintro (⟨_, _, ⟨_, _, _, ⟨w, ⟨hw1, hw2⟩, hwB, hweq⟩, h2⟩, rfl⟩ | rfl)
    · exact inr ⟨w, ⟨hw1, hw2⟩, hwB,
        (congrArg (fun t => t.1.1) hweq).trans (congrArg Subtype.val h2)⟩
    · exact inl rfl
  · rintro (rfl | ⟨w, ⟨hw1, hw2⟩, hwB, rfl⟩)
    · exact inr rfl
    · exact inl ⟨w, hw1, ⟨w, hw1, mem_filter.2 ⟨mem_univ _, hw2⟩,
        ⟨w, ⟨hw1, hw2⟩, hwB, rfl⟩, rfl⟩, rfl⟩
 rw [h3, q6]; have l : x ∉ B.image Subtype.val := by
  intro h; obtain ⟨w, _, heq⟩ := mem_image.1 h; exact w.2.1 heq
 have hpos : 1 ≤ M.rank := by simpa using jh M hx
 rw [card_insert_of_notMem l, card_image_of_injective _ Subtype.val_injective]
 exact and_congr_right (fun _ => by omega)
private theorem qg (M : FinMatroid E) {x y : E} (hxy : x ≠ y)
  (hx : M.IsIndep {x}) (hy : ¬ M.IsCocircuit {y} ∧ ¬ M.IsCocircuit {x, y})
  (B : Finset {z : E // z ≠ x ∧ z ≠ y}) :
  B ∈ (M.cdMinor x y).bases ↔ insert x (B.image Subtype.val) ∈ M.bases :=
 qr M hxy hx hy.1 B
private theorem jf (M : FinMatroid E) {x y : E} (hxy : x ≠ y)
  (hx : M.IsIndep {x}) (hy : ¬ M.IsCocircuit {y} ∧ ¬ M.IsCocircuit {x, y}) :
  (M.cdMinor x y).rank = M.rank - 1 := by
 obtain ⟨B, hB⟩ := (M.cdMinor x y).nonempty; rw [← q4 _ hB]; have t := (qg M hxy hx hy B).1 hB
 have hc := q4 M t; have q : x ∉ B.image Subtype.val := by
  intro h; obtain ⟨w, _, heq⟩ := mem_image.1 h; exact w.2.1 heq
 rw [card_insert_of_notMem q, card_image_of_injective _ Subtype.val_injective] at hc; omega
private theorem qp {x y : E} (hxy : x ≠ y) :
  Fintype.card {z : E // z ≠ x ∧ z ≠ y} = Fintype.card E - 2 := by
 rw [Fintype.card_subtype]; have w : univ.filter (fun z : E => z ≠ x ∧ z ≠ y) =
   (univ.erase x).erase y := by
  ext z; simp [and_comm]
 rw [w, card_erase_of_mem (mem_erase.2 ⟨hxy.symm, mem_univ y⟩),
   card_erase_of_mem (mem_univ x), card_univ]
 omega
private theorem kf (M : FinMatroid E) {x y : E} (hxy : x ≠ y)
   (hx : M.IsIndep {x}) (hy : ¬ M.IsCocircuit {y} ∧ ¬ M.IsCocircuit {x, y})
   (t : M.dual.IsIndep {y}) (c : ¬ M.dual.IsCocircuit {x} ∧ ¬ M.dual.IsCocircuit {y, x})
   (B : Finset {z : E // z ≠ x ∧ z ≠ y}) :
   B ∈ (M.cdMinor x y).dual.bases ↔ B.map (subtypeEquivRight (fun _ => and_comm)).toEmbedding ∈
      (M.dual.cdMinor y x).bases := by
 rw [q9, qg M hxy hx hy, qg M.dual hxy.symm t c, q9]
 suffices heq : univ \ insert y ((B.map
     (subtypeEquivRight (fun _ => and_comm)).toEmbedding).image Subtype.val) =
     insert x ((univ \ B).image Subtype.val) by rw [heq]
 ext z; simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_image,
   mem_map, coe_toEmbedding, Equiv.subtypeEquivRight_apply, Subtype.exists]
 by_cases w : z = x
 · subst w; simp [hxy]
 · by_cases q : z = y
   · subst q; simp [hxy.symm]
   · simp [w, q]
private theorem ks (M : FinMatroid E) {x y : E} (hxy : x ≠ y)
   (hx : M.IsIndep {x}) (hy : ¬ M.IsCocircuit {y} ∧ ¬ M.IsCocircuit {x, y})
   (I : Finset {z : E // z ≠ x ∧ z ≠ y}) :
   (M.cdMinor x y).IsIndep I ↔ M.IsIndep (insert x (I.image Subtype.val)) := by
 constructor
 · rintro ⟨B, hB, hIB⟩
   exact ⟨_, (qg M hxy hx hy B).1 hB, insert_subset_insert x (Finset.image_subset_image hIB)⟩
 · intro hI
   have c : insert x (I.image Subtype.val) ⊆ univ.erase y := by
    intro z hz; rcases mem_insert.1 hz with rfl | hz'
    · exact mem_erase.2 ⟨hxy, mem_univ z⟩
    · obtain ⟨w, _, rfl⟩ := mem_image.1 hz'
      exact mem_erase.2 ⟨w.2.2, mem_univ w.1⟩
   obtain ⟨J, hIJ, hJS, hJi, hJc⟩ := qd M hI c; have q : M.rk (univ.erase y) = M.rank := by
    obtain ⟨B, hB⟩ := (M.cdMinor x y).nonempty; have l := (qg M hxy hx hy B).1 hB
    apply le_antisymm (z6 M _)
    rw [← q4 M l, ← (q3 M _).1 ⟨_, l, Subset.rfl⟩]; apply zw M
    intro z hz; rcases mem_insert.1 hz with rfl | hz'
    · exact mem_erase.2 ⟨hxy, mem_univ z⟩
    · obtain ⟨w, _, rfl⟩ := mem_image.1 hz'
      exact mem_erase.2 ⟨w.2.2, mem_univ w.1⟩
   have h1 : J ∈ M.bases := (q6 M J).2 ⟨hJi, hJc.trans q⟩
   let B : Finset {z : E // z ≠ x ∧ z ≠ y} := univ.filter (fun w => w.1 ∈ J)
   have o : insert x (B.image Subtype.val) = J := by
    ext z; simp only [B, mem_insert, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
    constructor
    · rintro (rfl | ⟨_, ⟨_, _⟩, t, rfl⟩)
      · exact hIJ (mem_insert_self z _)
      · exact t
    · intro t
      by_cases h0 : z = x
      · exact inl h0
      · exact inr ⟨z, ⟨h0, ne_of_mem_erase (hJS t)⟩, t, rfl⟩
   exact ⟨B, (qg M hxy hx hy B).2 (o ▸ h1), fun w hw => mem_filter.2 ⟨mem_univ w,
      hIJ (mem_insert_of_mem (mem_image_of_mem Subtype.val hw))⟩⟩
private theorem je (M : FinMatroid E) {x y : E} (hxy : x ≠ y)
   (hx : M.IsIndep {x}) (hy : ¬ M.IsCocircuit {y} ∧ ¬ M.IsCocircuit {x, y})
   {C : Finset {z : E // z ≠ x ∧ z ≠ y}} (hC : (M.cdMinor x y).IsCircuit C) :
   M.IsCircuit (C.image Subtype.val) ∨ M.IsCircuit (insert x (C.image Subtype.val)) := by
 let C' := C.image Subtype.val
 have t : x ∉ C' := fun h => by
   obtain ⟨w, _, heq⟩ := mem_image.1 h; exact w.2.1 heq
 have c : ¬ M.IsIndep (insert x C') := fun h => hC.1 ((ks M hxy hx hy C).2 h)
 have q : ∀ z ∈ C', M.IsIndep (insert x (C'.erase z)) := by
   intro z hz; obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
   have heq : C'.erase w.1 = (C.erase w).image Subtype.val := by
     ext u; simp only [C', mem_erase, mem_image]; constructor
     · rintro ⟨hu, v, hv, rfl⟩
       exact ⟨v, ⟨fun h => hu (congrArg Subtype.val h), hv⟩, rfl⟩
     · rintro ⟨v, ⟨hv, hvC⟩, rfl⟩
       exact ⟨fun h => hv (Subtype.ext h), v, hvC, rfl⟩
   rw [heq]; exact (ks M hxy hx hy _).1 (hC.2 w hw)
 by_cases o : M.IsIndep C'
 · right
   refine ⟨c, fun z hz => ?_⟩
   rcases mem_insert.1 hz with rfl | hz'
   · rwa [erase_insert t]
   · have l : z ≠ x := fun h => t (h ▸ hz')
     have heq : (insert x C').erase z = insert x (C'.erase z) := by
       ext u; simp only [mem_erase, mem_insert]
       by_cases h1 : u = z <;> by_cases h2 : u = x <;> simp_all
     rw [heq]; exact q z hz'
 · left
   exact ⟨o, fun z hz => zm M (q z hz) (subset_insert x _)⟩
private theorem q5 (M : FinMatroid E) (hM : M.IsSimple) (x : E) : M.IsIndep {x} := by
 by_contra h; obtain ⟨C, hCx, hCc⟩ := zg M h; have := hM C hCc; have := card_le_card hCx
 rw [card_singleton] at this; omega
private theorem kv (M : FinMatroid E) (hM : M.IsSimple) {C : Finset E} (hC : C.card ≤ 2) :
 ¬ M.IsCircuit C := fun hc => by have := hM C hc; omega
private theorem qc (M : FinMatroid E) (hM : M.IsCosimple) (x y : E) :
   ¬ M.IsCocircuit {y} ∧ ¬ M.IsCocircuit {x, y} :=
 ⟨kv M.dual hM (by simp), kv M.dual hM Finset.card_le_two⟩
private theorem jq (M : FinMatroid E) {x y : E} (hxy : x ≠ y)
  (hx : M.IsIndep {x}) (hy : ¬ M.IsCocircuit {y} ∧ ¬ M.IsCocircuit {x, y})
  (t : M.dual.IsIndep {y}) (c : ¬ M.dual.IsCocircuit {x} ∧ ¬ M.dual.IsCocircuit {y, x})
  {K : Finset {z : E // z ≠ x ∧ z ≠ y}} (hK : (M.cdMinor x y).IsCocircuit K) :
  M.IsCocircuit (K.image Subtype.val) ∨ M.IsCocircuit (insert y (K.image Subtype.val)) := by
 let φ := subtypeEquivRight (fun z : E => (and_comm : z ≠ x ∧ z ≠ y ↔ z ≠ y ∧ z ≠ x))
 have hK' : (M.dual.cdMinor y x).IsCircuit (K.map φ.toEmbedding) := by
  have l : ∀ I : Finset {z : E // z ≠ x ∧ z ≠ y},
      (M.cdMinor x y).dual.IsIndep I ↔ (M.dual.cdMinor y x).IsIndep (I.map φ.toEmbedding) := by
    intro I; constructor
    · rintro ⟨B, hB, hIB⟩
      exact ⟨B.map φ.toEmbedding, (kf M hxy hx hy t c B).1 hB, map_subset_map.2 hIB⟩
    · rintro ⟨B, hB, hIB⟩
      refine ⟨B.map φ.symm.toEmbedding, ?_, fun z hz => by
       simpa using mem_map_of_mem φ.symm.toEmbedding (hIB (mem_map_of_mem φ.toEmbedding hz))⟩
      rw [kf M hxy hx hy t c]
      convert hB using 1; ext z; simp [φ]
  refine ⟨fun h => hK.1 ((l K).2 h), fun w hw => ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_map.1 hw
  have h0 : (K.map φ.toEmbedding).erase (φ.toEmbedding u) = (K.erase u).map φ.toEmbedding := by
    ext v; simp [mem_erase]
  rw [h0]; exact (l _).1 (hK.2 u hu)
 have q := je M.dual hxy.symm t c hK'
 have o : (K.map φ.toEmbedding).image Subtype.val = K.image Subtype.val := by
  ext z; simp only [φ, mem_image, mem_map, coe_toEmbedding,
    Equiv.subtypeEquivRight_apply, Subtype.exists]
  constructor
  · rintro ⟨_, _, ⟨w, ⟨hw1, hw2⟩, hwK, hwe⟩, rfl⟩
    exact ⟨w, ⟨hw1, hw2⟩, hwK, congrArg Subtype.val hwe⟩
  · rintro ⟨w, ⟨hw1, hw2⟩, hwK, rfl⟩
    exact ⟨w, ⟨hw2, hw1⟩, ⟨w, ⟨hw1, hw2⟩, hwK, rfl⟩, rfl⟩
 rwa [o] at q
private theorem f7
   (M : FinMatroid E) (hg : M.HasGirthFour) (hcs : M.IsCosimple) {x y : E} (hxy : x ≠ y) :
   (M.cdMinor x y).IsSimple := by
 have w : M.IsSimple := fun C hC => le_of_succ_le (hg C hC)
 intro C hC; rcases je M hxy (q5 M w x) (qc M hcs x y) hC with h | h
 · have hc := hg _ h
   rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
 · have hc := hg _ h
   have q := card_insert_le x (C.image Subtype.val)
   rw [card_image_of_injective _ Subtype.val_injective] at q; omega
private theorem j8
   (M : FinMatroid E) (hs : M.IsSimple) (w : M.HasCogirthFour) {x y : E} (hxy : x ≠ y) :
   (M.cdMinor x y).IsCosimple := by
 have hcs : M.IsCosimple := fun C hC => le_of_succ_le (w C hC)
 have q : ¬ M.dual.IsCocircuit {x} ∧ ¬ M.dual.IsCocircuit {y, x} := by
   simp only [FinMatroid.IsCocircuit, g2]; exact ⟨kv M hs (by simp), kv M hs Finset.card_le_two⟩
 intro K hK; rcases jq M hxy (q5 M hs x) (qc M hcs x y) (q5 M.dual hcs y) q hK with h | h
 · have hc := w _ h
   rw [card_image_of_injective _ Subtype.val_injective] at hc; omega
 · have hc := w _ h
   have t := card_insert_le y (K.image Subtype.val)
   rw [card_image_of_injective _ Subtype.val_injective] at t; omega
end

/-! ### Base-Cobase Count `bcCount` and Basis-Pair Invariant `deltaPair` -/

section
variable {E : Type*} [DecidableEq E] [Fintype E]
private theorem j1 {α : Type*} [DecidableEq α] (S : Finset (Finset α)) (f : Finset α → Finset α)
  (w : ∀ A ∈ S, f A ∈ S ∧ f (f A) = A ∧ f A ≠ A) :
  2 * (S.image (fun A => s(A, f A))).card = S.card := by
 have q : ∀ p ∈ S.image (fun A => s(A, f A)), (S.filter (fun A => s(A, f A) = p)).card = 2 := by
  intro p hp; obtain ⟨A, hA, rfl⟩ := mem_image.1 hp; obtain ⟨hfS, hff, hne⟩ := w A hA
  have c : S.filter (fun B => s(B, f B) = s(A, f A)) = {A, f A} := by
   ext B; simp only [mem_filter, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
     mem_insert, mem_singleton]
   constructor
   · rintro ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
     · exact inl rfl
     · exact inr rfl
   · rintro (rfl | rfl)
     · exact ⟨hA, inl ⟨rfl, rfl⟩⟩
     · exact ⟨hfS, inr ⟨rfl, hff⟩⟩
  rw [c, card_pair hne.symm]
 have t := card_eq_sum_card_image (fun A => s(A, f A)) S
 rw [t, sum_congr rfl q, sum_const, smul_eq_mul, mul_comm]
private theorem qn (M : FinMatroid E) (hE : 0 < Fintype.card E) :
   2 * M.bcCount = M.baseCobase.card := by
 apply j1 M.baseCobase (fun B => univ \ B)
 intro B hB; have h1 := (mem_filter.1 hB).1; have h2 := (mem_filter.1 hB).2
 have w : univ \ (univ \ B) = B := by ext z; simp
 refine ⟨mem_filter.2 ⟨h2, by rwa [w]⟩, w, fun q => ?_⟩
 obtain ⟨z⟩ := card_pos_iff.1 hE; by_cases hz : z ∈ B
 · have : z ∈ univ \ B := by rwa [q]
   exact (mem_sdiff.1 this).2 hz
 · have : z ∈ univ \ B := mem_sdiff.2 ⟨mem_univ z, hz⟩
   rw [q] at this; exact hz this
private theorem jv (M : FinMatroid E) (e : E) :
  M.bcCount = (M.baseCobase.filter (fun B => e ∈ B)).card := by
 have w : (M.baseCobase.filter (fun B => e ∈ B)).card +
    (M.baseCobase.filter (fun B => e ∉ B)).card = M.baseCobase.card :=
  card_filter_add_card_filter_not _
 have q : (M.baseCobase.filter (fun B => e ∈ B)).card =
    (M.baseCobase.filter (fun B => e ∉ B)).card := by
  refine card_bij (fun B _ => univ \ B) ?_ ?_ ?_
  · intro B hB
    have hBm := (mem_filter.1 hB).1; have heB := (mem_filter.1 hB).2
    have h1 := (mem_filter.1 hBm).1; have h2 := (mem_filter.1 hBm).2
    have hcc : univ \ (univ \ B) = B := by ext z; simp
    exact mem_filter.2 ⟨mem_filter.2 ⟨h2, by rwa [hcc]⟩, by simp [heB]⟩
  · intro B1 _ B2 _ t
    ext z; have h := Finset.ext_iff.1 t z; simp only [mem_sdiff, mem_univ, true_and] at h
    exact Decidable.not_iff_not.1 h
  · intro B hB
    have hBm := (mem_filter.1 hB).1; have heB := (mem_filter.1 hB).2
    have h1 := (mem_filter.1 hBm).1; have h2 := (mem_filter.1 hBm).2
    have hcc : univ \ (univ \ B) = B := by ext z; simp
    exact ⟨univ \ B, mem_filter.2 ⟨mem_filter.2 ⟨h2, by rwa [hcc]⟩, by simp [heB]⟩, hcc⟩
 have h2 := qn M (card_pos_iff.2 ⟨e⟩); omega
private theorem zh (M : FinMatroid E) : 0 < M.bcCount ↔ M.baseCobase.Nonempty := by
 simp [FinMatroid.bcCount, card_pos]
private theorem qj (M : FinMatroid E) (h : 0 < M.bcCount) : Fintype.card E = 2 * M.rank := by
 obtain ⟨B, hB⟩ := (zh M).1 h; have h1 := q4 M (mem_filter.1 hB).1
 have h2 := q4 M (mem_filter.1 hB).2; rw [card_sdiff_of_subset (subset_univ B), card_univ] at h2
 have := B.card_le_univ; omega
private theorem ki (M : FinMatroid E) : M.dual.bcCount = M.bcCount := by
 suffices h : M.dual.baseCobase = M.baseCobase by simp [FinMatroid.bcCount, h]
 ext B; simp only [FinMatroid.baseCobase, mem_filter, q9]
 have w : univ \ (univ \ B) = B := by ext z; simp
 rw [w, and_comm]
private theorem qi {E1 E2 : Type*} [DecidableEq E1] [Fintype E1]
   [DecidableEq E2] [Fintype E2] {M1 : FinMatroid E1} {M2 : FinMatroid E2}
   (h : IsMatroidIso M1 M2) : M1.bcCount = M2.bcCount := by
 obtain ⟨φ, hφ⟩ := h; by_cases hE : Fintype.card E1 = 0
 · have h0 : Fintype.card E2 = 0 := by rw [← Fintype.card_congr φ, hE]
   have w : ∀ B : Finset E1, B = ∅ := fun B =>
    card_eq_zero.1 (Nat.eq_zero_of_le_zero (hE ▸ B.card_le_univ))
   have q : ∀ B : Finset E2, B = ∅ := fun B =>
    card_eq_zero.1 (Nat.eq_zero_of_le_zero (h0 ▸ B.card_le_univ))
   have h3 : M1.baseCobase = {∅} := by
    obtain ⟨B, hB⟩ := M1.nonempty; rw [w B] at hB; have hu : (univ : Finset E1) = ∅ := w _
    ext A; rw [w A]; simp [FinMatroid.baseCobase, hu, hB]
   have h5 : M2.baseCobase = {∅} := by
    obtain ⟨B, hB⟩ := M2.nonempty; rw [q B] at hB; have hu : (univ : Finset E2) = ∅ := q _
    ext A; rw [q A]; simp [FinMatroid.baseCobase, hu, hB]
   simp [FinMatroid.bcCount, h3, h5]
 · have t : 0 < Fintype.card E1 := Nat.pos_of_ne_zero hE
   have c : 0 < Fintype.card E2 := by rwa [← Fintype.card_congr φ]
   have hcard : M1.baseCobase.card = M2.baseCobase.card := by
    refine card_bij (fun B _ => B.map φ.toEmbedding) ?_ ?_ ?_
    · intro B hB
      have h1 := (hφ B).1 (mem_filter.1 hB).1; have h2 := (hφ (univ \ B)).1 (mem_filter.1 hB).2
      have o : (univ \ B).map φ.toEmbedding = univ \ B.map φ.toEmbedding := by
       ext z; simp only [mem_map, mem_sdiff, mem_univ, true_and, coe_toEmbedding]; constructor
       · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact ha (φ.injective hab ▸ hb)
       · intro hn
         exact ⟨φ.symm z, fun h => hn ⟨φ.symm z, h, φ.apply_symm_apply z⟩, φ.apply_symm_apply z⟩
      exact mem_filter.2 ⟨h1, o ▸ h2⟩
    · intro B1 _ B2 _ h7
      ext x; have := Finset.ext_iff.1 h7 (φ x); simpa using this
    · intro B hB
      let A := B.map φ.symm.toEmbedding
      have l : A.map φ.toEmbedding = B := by ext z; simp [A]
      have h6 : (univ \ A).map φ.toEmbedding = univ \ B := by
       ext z; simp [A]
      exact ⟨A, mem_filter.2 ⟨(hφ A).2 (l ▸ (mem_filter.1 hB).1),
        (hφ _).2 (h6 ▸ (mem_filter.1 hB).2)⟩, l⟩
   have := qn M1 t; have := qn M2 c; omega
private theorem gp {E1 E2 : Type*} [DecidableEq E1] [Fintype E1]
  [DecidableEq E2] [Fintype E2] {M1 : FinMatroid E1} {M2 : FinMatroid E2}
  (h : IsMatroidIso M1 M2) : IsMatroidIso M2 M1 := by
 obtain ⟨φ, hφ⟩ := h; refine ⟨φ.symm, fun B => ?_⟩
 rw [hφ]; have w : (B.map φ.symm.toEmbedding).map φ.toEmbedding = B := by ext z; simp
 rw [w]
private theorem pa6 {E1 E2 E3 : Type*} [DecidableEq E1] [Fintype E1]
  [DecidableEq E2] [Fintype E2] [DecidableEq E3] [Fintype E3]
  {M1 : FinMatroid E1} {M2 : FinMatroid E2} {M3 : FinMatroid E3}
  (h1 : IsMatroidIso M1 M2) (h2 : IsMatroidIso M2 M3) : IsMatroidIso M1 M3 := by
 obtain ⟨φ₁, hφ₁⟩ := h1; obtain ⟨φ₂, hφ₂⟩ := h2; refine ⟨φ₁.trans φ₂, fun B => ?_⟩
 rw [hφ₁, hφ₂, Finset.map_map]; rfl
private theorem cb {E1 E2 : Type*} [DecidableEq E1] [Fintype E1]
   [DecidableEq E2] [Fintype E2] {M1 : FinMatroid E1} {M2 : FinMatroid E2}
   (h : IsMatroidIso M1 M2) : IsMatroidIso M1.dual M2.dual := by
 obtain ⟨φ, hφ⟩ := h; refine ⟨φ, fun B => ?_⟩
 rw [q9, q9, hφ]
 suffices heq : (univ \ B).map φ.toEmbedding = univ \ B.map φ.toEmbedding by
   rw [heq]
 ext z; simp only [mem_map, mem_sdiff, mem_univ, true_and, coe_toEmbedding]; constructor
 · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩; exact ha (φ.injective hab ▸ hb)
 · intro hn
   exact ⟨φ.symm z, fun h => hn ⟨φ.symm z, h, φ.apply_symm_apply z⟩, φ.apply_symm_apply z⟩
private theorem gd (M : FinMatroid E) {x y : E} (hxy : x ≠ y) (hE : 3 ≤ Fintype.card E)
  (hx : M.IsIndep {x}) (hy : ¬ M.IsCocircuit {y} ∧ ¬ M.IsCocircuit {x, y}) :
  (M.cdMinor x y).bcCount = M.cdMinorCount x y := by
 let rem := (univ.erase x).erase y
 let S := rem.powerset.filter (fun A => insert x A ∈ M.bases ∧ insert x (rem \ A) ∈ M.bases)
 have q : 0 < Fintype.card {z : E // z ≠ x ∧ z ≠ y} := by
  have := qp hxy; omega
 have t : rem.Nonempty := by
  have hc : rem.card = Fintype.card E - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, mem_univ y⟩),
       card_erase_of_mem (mem_univ x), card_univ]
    omega
  exact card_pos.1 (by omega)
 have h1 := qn (M.cdMinor x y) q; have h2 : 2 * M.cdMinorCount x y = S.card := by
  apply j1 S (fun A => rem \ A)
  intro A hA; have hAr : A ⊆ rem := mem_powerset.1 (mem_filter.1 hA).1
  have hp := (mem_filter.1 hA).2; have h0 : rem \ (rem \ A) = A := Finset.sdiff_sdiff_eq_self hAr
  refine ⟨mem_filter.2 ⟨mem_powerset.2 sdiff_subset, hp.2, by rw [h0]; exact hp.1⟩,
    h0, fun heq => ?_⟩
  obtain ⟨z, hz⟩ := t; by_cases o : z ∈ A
  · exact (mem_sdiff.1 (heq ▸ o)).2 o
  · exact o (heq ▸ mem_sdiff.2 ⟨hz, o⟩)
 have h3 : (M.cdMinor x y).baseCobase.card = S.card := by
  refine card_bij (fun B _ => B.image Subtype.val) ?_ ?_ ?_
  · intro B hB
    have h5 := (qg M hxy hx hy B).1 (mem_filter.1 hB).1
    have h6 := (qg M hxy hx hy (univ \ B)).1 (mem_filter.1 hB).2
    have l : B.image Subtype.val ⊆ rem := fun z hz => by
     obtain ⟨w, _, rfl⟩ := mem_image.1 hz
     exact mem_erase.2 ⟨w.2.2, mem_erase.2 ⟨w.2.1, mem_univ w.1⟩⟩
    have hcomp : (univ \ B).image Subtype.val = rem \ B.image Subtype.val := by
     ext z; simp only [rem, mem_image, mem_sdiff, mem_univ, true_and, mem_erase, Subtype.exists]
     constructor
     · rintro ⟨_, ⟨h1', h2'⟩, hnB, rfl⟩
       exact ⟨⟨h2', h1', trivial⟩, fun ⟨_, _, hB', heq⟩ => hnB (by cases heq; exact hB')⟩
     · rintro ⟨⟨h2', h1', _⟩, hno⟩
       exact ⟨z, ⟨h1', h2'⟩, fun hB' => hno ⟨z, ⟨h1', h2'⟩, hB', rfl⟩, rfl⟩
    exact mem_filter.2 ⟨mem_powerset.2 l, h5, hcomp ▸ h6⟩
  · intro B1 _ B2 _ heq
    ext w; have := Finset.ext_iff.1 heq w.1; simpa [mem_image, w.2.1, w.2.2] using this
  · intro A hA
    have hAr : A ⊆ rem := mem_powerset.1 (mem_filter.1 hA).1; have hp := (mem_filter.1 hA).2
    let B : Finset {z : E // z ≠ x ∧ z ≠ y} := univ.filter (fun w => w.1 ∈ A)
    have c : B.image Subtype.val = A := by
     ext z; simp only [B, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
     refine ⟨fun ⟨_, _, hz, rfl⟩ => hz, fun hz => ?_⟩
     have hr := hAr hz; exact ⟨z, ⟨(mem_erase.1 (mem_erase.1 hr).2).1, (mem_erase.1 hr).1⟩, hz, rfl⟩
    have hcomp : (univ \ B).image Subtype.val = rem \ A := by
     ext z; simp only [B, rem, mem_image, mem_sdiff, mem_univ, true_and,
       mem_filter, mem_erase, Subtype.exists]
     exact ⟨fun ⟨_, ⟨h1', h2'⟩, hnA, rfl⟩ => ⟨⟨h2', h1', trivial⟩, hnA⟩,
        fun ⟨⟨h2', h1', _⟩, hnA⟩ => ⟨z, ⟨h1', h2'⟩, hnA, rfl⟩⟩
    exact ⟨B, mem_filter.2 ⟨(qg M hxy hx hy B).2 (c ▸ hp.1),
      (qg M hxy hx hy _).2 (hcomp ▸ hp.2)⟩, c⟩
 omega
private theorem g5 {E : Type*} [DecidableEq E] (I₁ I₂ J1 J2 : Finset E) :
   J1.val + J2.val = I₁.val + I₂.val ↔ J1 ∪ J2 = I₁ ∪ I₂ ∧ J1 ∩ J2 = I₁ ∩ I₂ := by
 constructor
 · intro h
   have w : ∀ z : E, Multiset.count z J1.val + Multiset.count z J2.val =
      Multiset.count z I₁.val + Multiset.count z I₂.val := fun z => by
     simpa [Multiset.count_add] using congrArg (Multiset.count z) h
   have hcv : ∀ (A : Finset E) (z : E), Multiset.count z A.val = if z ∈ A then 1 else 0 :=
     fun A z => Multiset.count_eq_of_nodup A.nodup
   refine ⟨Finset.ext (fun z => ?_), Finset.ext (fun z => ?_)⟩
   · have hz := w z
     simp only [hcv] at hz; simp only [mem_union]; by_cases h1 : z ∈ J1 <;> by_cases h2 : z ∈ J2 <;>
      by_cases h3 : z ∈ I₁ <;> by_cases h4 : z ∈ I₂ <;> simp_all
   · have hz := w z
     simp only [hcv] at hz; simp only [mem_inter]; by_cases h1 : z ∈ J1 <;> by_cases h2 : z ∈ J2 <;>
      by_cases h3 : z ∈ I₁ <;> by_cases h4 : z ∈ I₂ <;> simp_all
 · rintro ⟨hu, hi⟩
   have hcv : ∀ (A : Finset E) (z : E), Multiset.count z A.val = if z ∈ A then 1 else 0 :=
     fun A z => Multiset.count_eq_of_nodup A.nodup
   ext z; rw [Multiset.count_add, Multiset.count_add, hcv, hcv, hcv, hcv]
   have h1 := Finset.ext_iff.1 hu z; have h2 := Finset.ext_iff.1 hi z; simp only [mem_union] at h1
   simp only [mem_inter] at h2; by_cases a : z ∈ J1 <;> by_cases b : z ∈ J2 <;>
     by_cases c : z ∈ I₁ <;> by_cases d : z ∈ I₂ <;> simp_all
private theorem z5 (M : FinMatroid E) {I₁ I₂ : Finset E}
  (h7 : M.IsIndep I₁) (_hI2 : M.IsIndep I₂) (hcard : I₁.card = I₂.card)
  (h3 : I₁ ≠ I₂) (h8 : M.rk (I₁ ∪ I₂) = I₁.card) :
  let C : Finset {x : E // x ∈ I₁ ∪ I₂} := univ.filter fun x => x.1 ∈ I₁ ∩ I₂
  deltaPair M I₁ I₂ = ((M.restrict (I₁ ∪ I₂)).contract C).bcCount := by
 intro C; let U := I₁ ∪ I₂; let K := I₁ ∩ I₂; let N := (M.restrict U).contract C
 have h5 : C.image Subtype.val = K := Finset.ext fun z => by
  simp only [C, K, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
  exact ⟨fun ⟨_, _, h, rfl⟩ => h, fun h => ⟨z, inter_subset_union h, h, rfl⟩⟩
 have c : (M.restrict U).IsIndep C := (k4 M U C).2 (h5.symm ▸ zm M h7 inter_subset_left)
 let t : Finset {x : U // x ∉ C} → Finset E := fun A => A.image (fun x => x.1.1) ∪ K
 have o : ∀ A, A ∈ N.bases ↔ M.IsIndep (t A) ∧ (t A).card = I₁.card := fun A => by
  have h9 : (A.image Subtype.val ∪ C).image Subtype.val = t A := by
   rw [image_union, h5, image_image]; rfl
  rw [z7 _ Subset.rfl c ((q3 _ C).1 c).symm,
   qk, ← card_image_of_injective _ Subtype.val_injective, h9, h8]
 obtain ⟨z0, hz0⟩ : (I₁ \ I₂).Nonempty := nonempty_iff_ne_empty.2 fun h =>
  h3 (eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.1 h) hcard.symm.le)
 have ha : 0 < Fintype.card {x : U // x ∉ C} := card_pos_iff.2
  ⟨⟨⟨z0, mem_union_left _ (mem_sdiff.1 hz0).1⟩, fun h =>
   (mem_sdiff.1 hz0).2 (mem_inter.1 (mem_filter.1 h).2).2⟩⟩
 let P := (M.indepFinset ×ˢ M.indepFinset).filter fun p =>
  p.1.card = p.2.card ∧ p.1.val + p.2.val = I₁.val + I₂.val
 have hb : 2 * deltaPair M I₁ I₂ = P.card := by
  change 2 * (P.image fun p => s(p.1, p.2)).card = P.card
  rw [card_eq_sum_card_image (fun p : Finset E × Finset E => s(p.1, p.2)) P,
   sum_congr rfl fun q hq => show (P.filter _).card = 2 by
    obtain ⟨⟨J1, J2⟩, hp, rfl⟩ := mem_image.1 hq; obtain ⟨hpr, hc, hm⟩ := mem_filter.1 hp
    have hf : J1 ≠ J2 := fun h => by
      subst h; obtain ⟨hu, hi⟩ := (g5 I₁ I₂ J1 J1).mp hm
      rw [union_self] at hu; rw [inter_self] at hi
      exact h3 (eq_of_subset_of_card_le (fun z hz => (mem_inter.1
        (hi ▸ hu.symm ▸ mem_union_left _ hz)).2) hcard.symm.le)
    have hg : (J2, J1) ∈ P := mem_filter.2
      ⟨mem_product.2 (mem_product.1 hpr).symm, hc.symm, add_comm J2.val _ ▸ hm⟩
    rw [show P.filter _ = {(J1, J2), (J2, J1)} by
      ext ⟨A1, A2⟩; simp only [mem_filter, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
        Prod.swap_prod_mk, mem_insert, mem_singleton]
      exact ⟨And.right, fun h => h.elim (fun ⟨e1, e2⟩ => ⟨e1 ▸ e2 ▸ hp, inl ⟨e1, e2⟩⟩)
        fun ⟨e1, e2⟩ => ⟨e1 ▸ e2 ▸ hg, inr ⟨e1, e2⟩⟩⟩,
      card_pair fun h => hf (mk.inj h).1],
   sum_const, smul_eq_mul, mul_comm]
 have l : N.baseCobase.card = P.card := card_bij (fun A _ => (t A, t (univ \ A))) (fun A hA => by
   have h1 := (o A).1 (mem_filter.1 hA).1; have h2 := (o (univ \ A)).1 (mem_filter.1 hA).2
   refine mem_filter.2 ⟨mem_product.2 ⟨(qb M _).2 h1.1, (qb M _).2 h2.1⟩, h1.2.trans h2.2.symm,
    (g5 I₁ I₂ _ _).2 ⟨Finset.ext fun z => ⟨fun hz => by
      rcases mem_union.1 hz with h | h <;> rcases mem_union.1 h with h' | h'
      any_goals (obtain ⟨v, _, rfl⟩ := mem_image.1 h'; exact v.1.2)
      all_goals exact inter_subset_union h', fun hz => by
      by_cases zk : z ∈ K; · exact mem_union_left _ (mem_union_right _ zk)
      let v : {x : U // x ∉ C} := ⟨⟨z, hz⟩, fun h => zk (mem_filter.1 h).2⟩
      exact if hv : v ∈ A then mem_union_left _ (mem_union_left _
        (mem_image_of_mem _ hv)) else mem_union_right _ (mem_union_left _
         (mem_image_of_mem _ (mem_sdiff.2 ⟨mem_univ v, hv⟩)))⟩,
      Finset.ext fun z => ⟨fun hz => by
        rcases mem_union.1 (mem_inter.1 hz).1 with h1' | hk; swap; · exact hk
        rcases mem_union.1 (mem_inter.1 hz).2 with h2' | hk; swap; · exact hk
        obtain ⟨v1, hv1, rfl⟩ := mem_image.1 h1'; obtain ⟨v2, hv2, he⟩ := mem_image.1 h2'
        exact ((mem_sdiff.1 hv2).2 (Subtype.ext (Subtype.ext he) ▸ hv1)).elim,
        fun hk => mem_inter.2 ⟨mem_union_right _ hk, mem_union_right _ hk⟩⟩⟩⟩)
  (fun A1 _ A2 _ he => Finset.ext fun v => by
   have hz := Finset.ext_iff.1 (mk.inj he).1 v.1.1
   have hh : v.1.1 ∉ K := fun h => v.2 (mem_filter.2 ⟨mem_univ _, h⟩)
   have hw : ∀ w : {x : U // x ∉ C}, w.1.1 = v.1.1 ↔ w = v := fun w =>
    ⟨fun h => Subtype.ext (Subtype.ext h), fun h => h ▸ rfl⟩
   simpa only [t, mem_union, hh, or_false, mem_image, hw, exists_eq_right] using hz)
  (fun ⟨J1, J2⟩ hp => by
   obtain ⟨hpr, hJc, hm⟩ := mem_filter.1 hp; obtain ⟨hu, hi⟩ := (g5 I₁ I₂ J1 J2).mp hm
   have h6 : J1.card = I₁.card := by
    have a : (J1 ∪ J2).card + (J1 ∩ J2).card = J1.card + J2.card := card_union_add_card_inter J1 J2
    have b : (I₁ ∪ I₂).card + (I₁ ∩ I₂).card = I₁.card + I₂.card := card_union_add_card_inter I₁ I₂
    have hl : J1.card + J2.card = I₁.card + I₂.card := a.symm.trans (by rw [hu, hi, b])
    dsimp only at hJc; omega
   let A : Finset {x : U // x ∉ C} := univ.filter (·.1.1 ∈ J1)
   have hA1 : t A = J1 := Finset.ext fun z => by
    by_cases zk : z ∈ K
    · have : z ∈ J1 ∩ J2 := hi.symm ▸ zk
      simp [t, zk, (mem_inter.1 this).1]
    · simp only [t, A, mem_union, zk, or_false, mem_image, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun hz =>
        ⟨⟨⟨z, show z ∈ U by dsimp [U]; rw [← hu]; exact mem_union_left _ hz⟩, fun h => zk
          (mem_filter.1 h).2⟩, hz, rfl⟩⟩
   have h0 : t (univ \ A) = J2 := Finset.ext fun z => by
    by_cases zk : z ∈ K
    · have : z ∈ J1 ∩ J2 := hi.symm ▸ zk
      simp [t, zk, (mem_inter.1 this).2]
    · simp only [t, A, mem_union, zk, or_false, mem_image, mem_sdiff,
        mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨v, hn, e⟩ => e ▸ (mem_union.1 (show v.1.1 ∈ J1 ∪ J2 by
         rw [hu]; exact v.1.2)).resolve_left hn,
        fun hz => ⟨⟨⟨z, show z ∈ U by dsimp [U]; rw [← hu]; exact mem_union_right _ hz⟩,
         fun h => zk (mem_filter.1 h).2⟩,
         fun h1 => zk (show z ∈ K by dsimp [K]; rw [← hi]; exact mem_inter.2 ⟨h1, hz⟩), rfl⟩⟩
   exact ⟨A, mem_filter.2 ⟨(o A).2 ⟨hA1.symm ▸ (qb M _).1 (mem_product.1 hpr).1, hA1.symm ▸ h6⟩,
     (o _).2 ⟨h0.symm ▸ (qb M _).1 (mem_product.1 hpr).2,
       h0.symm ▸ hJc.symm.trans h6⟩⟩, Prod.ext hA1 h0⟩)
 have hj : 2 * N.bcCount = N.baseCobase.card := qn N ha
 rw [l, ← hb] at hj; change deltaPair M I₁ I₂ = N.bcCount; omega
private theorem k8 (M : FinMatroid E) {B1 B2 : Finset E} (h7 : B1 ∈ M.bases) (h8 : B2 ∈ M.bases)
   (hE : Fintype.card E = 2 * M.rank) (hd : (B1 \ B2).card = M.rank) (hr : 0 < M.rank) :
   deltaPair M B1 B2 = M.bcCount := by
 have c := q4 M h7; have h9 := q4 M h8; have hg := card_sdiff_add_card_inter B1 B2
 have w : B1 ∩ B2 = ∅ := card_eq_zero.1 (by omega)
 have o : Disjoint B1 B2 := Finset.disjoint_iff_inter_eq_empty.2 w
 have q : B1 ∪ B2 = univ := eq_univ_of_card _ (by rw [card_union_of_disjoint o, c, h9, hE]; omega)
 have ha : B1 ≠ B2 := fun h => by subst h; simp at hd; omega
 have h2 : M.rk (B1 ∪ B2) = B1.card := by rw [q, pat, c]
 rw [z5 M ⟨B1, h7, Subset.rfl⟩ ⟨B2, h8, Subset.rfl⟩ (c.trans h9.symm) ha h2]; apply qi
 let C : Finset {x : E // x ∈ B1 ∪ B2} := univ.filter (fun x => x.1 ∈ B1 ∩ B2)
 have t : C = ∅ := by ext x; simp [C, w]
 let l : {x : {x : E // x ∈ B1 ∪ B2} // x ∉ C} ↪ E :=
   ⟨fun v => v.1.1, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
 have h0 : ∀ A : Finset {x : {x : E // x ∈ B1 ∪ B2} // x ∉ C},
     (A.image Subtype.val).image Subtype.val = A.map l := fun A => by
   ext z; simp only [l, mem_map]; constructor
   · intro hz
     obtain ⟨u, hu, rfl⟩ := mem_image.1 hz; obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
     exact ⟨v, hv, rfl⟩
   · rintro ⟨v, hv, rfl⟩
     exact mem_image_of_mem Subtype.val (mem_image_of_mem Subtype.val hv)
 refine ⟨{
      toFun := fun v => v.1.1
      invFun := fun z => ⟨⟨z, by rw [q]; exact mem_univ z⟩, fun h => notMem_empty _ (by rwa [← t])⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => rfl }, fun A => ?_⟩
 rw [ko]; have h3 : ((M.restrict (B1 ∪ B2)).rk C) = 0 := by rw [t, paw]
 constructor
 · intro h6
   have hB := h6 ∅ (empty_subset C) (zz _) (by rw [h3, card_empty])
   rw [union_empty, qk, h2, c] at hB; rw [q6]; refine ⟨(h0 A) ▸ hB.1, ?_⟩
   change (A.map l).card = M.rank
   rw [card_map, ← hB.2, card_image_of_injective _ Subtype.val_injective]
 · intro hb I hf _ _
   have h5 : I = ∅ := Finset.subset_empty.1 (t ▸ hf); rw [h5, union_empty, qk, h2, c]
   have h1 := (q6 M (A.map l)).1 hb; refine ⟨(h0 A).symm ▸ h1.1, ?_⟩
   rw [card_image_of_injective _ Subtype.val_injective, ← card_map l, h1.2]
end

/-! ## Section 2: Edmonds Two-Basis Criterion and Contraction-Deletion Reductions -/

section
variable {E : Type*} [DecidableEq E] [Fintype E]
private theorem pa3 (M : FinMatroid E) {B : Finset E} (hB : B ∈ M.bases) : ∀ (ps : List (E × E)),
   (ps.map Prod.fst).Nodup → (ps.map Prod.snd).Nodup →
   (∀ p ∈ ps, p.1 ∉ B ∧ p.2 ∈ B ∧ insert p.1 (B.erase p.2) ∈ M.bases) →
   (∀ (i j : Fin ps.length), i < j → insert (ps.get i).1 (B.erase (ps.get j).2) ∉ M.bases) →
   (B \ (ps.map Prod.snd).toFinset) ∪ (ps.map Prod.fst).toFinset ∈ M.bases
 | [], _, _, _, _ => by simpa using hB
 | p :: qs, hnd1, hnd2, hmem, hnc => by
  obtain ⟨hp1, hp2, hsw⟩ := hmem p List.mem_cons_self
  let I := (B \ (qs.map Prod.snd).toFinset) ∪ (qs.map Prod.fst).toFinset
  have hI : I ∈ M.bases := pa3 M hB qs (List.nodup_cons.1 hnd1).2 (List.nodup_cons.1 hnd2).2
     (fun q hq => hmem q (List.mem_cons_of_mem p hq))
     (fun i j hij => hnc i.succ j.succ (Fin.succ_lt_succ_iff.2 hij))
  have hp1n : p.1 ∉ (qs.map Prod.fst).toFinset :=
   fun h => (List.nodup_cons.1 hnd1).1 (List.mem_toFinset.1 h)
  have hp2n : p.2 ∉ (qs.map Prod.snd).toFinset :=
   fun h => (List.nodup_cons.1 hnd2).1 (List.mem_toFinset.1 h)
  have hp1I : p.1 ∉ I := fun h => (mem_union.1 h).elim (fun h1 => hp1 (mem_sdiff.1 h1).1) hp1n
  have hp2I : p.2 ∈ I := mem_union_left _ (mem_sdiff.2 ⟨hp2, hp2n⟩)
  obtain ⟨C, hCc, _, hCsub, hCiff⟩ := jg M hB hp1
  have hCsubI : C.erase p.2 ⊆ insert p.1 (I.erase p.2) := fun z hz => by
   obtain ⟨hzp, hzC⟩ := mem_erase.1 hz; rcases mem_insert.1 (hCsub hzC) with rfl | hzB
   · exact mem_insert_self p.1 _
   · refine mem_insert_of_mem (mem_erase.2 ⟨hzp, mem_union_left _
       (mem_sdiff.2 ⟨hzB, fun hzq => ?_⟩)⟩)
     obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hzq)
     obtain ⟨idx, rfl⟩ := List.get_of_mem hq
     exact hnc ⟨0, Nat.succ_pos _⟩ idx.succ (Fin.succ_pos idx) ((hCiff _ hzB).1 hzC)
  have hp2f : p.2 ∉ (qs.map Prod.fst).toFinset := fun h => by
   obtain ⟨q, hq, he⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
   exact (hmem q (List.mem_cons_of_mem p hq)).1 (he ▸ hp2)
  have heq : (B \ ((p :: qs).map Prod.snd).toFinset) ∪ ((p :: qs).map Prod.fst).toFinset =
     insert p.1 (I.erase p.2) := by
   ext z; simp only [I, List.map_cons, List.toFinset_cons, mem_union, mem_sdiff,
     mem_insert, mem_erase]
   by_cases h1 : z = p.1
   · rw [h1]; tauto
   · by_cases h2 : z = p.2
     · rw [h2]; tauto
     · tauto
  rw [heq]; have hcard : (insert p.1 (I.erase p.2)).card = M.rank := by
   rw [card_insert_of_notMem (fun h => hp1I (mem_of_mem_erase h)), card_erase_of_mem hp2I, q4 M hI]
   have hpos : 0 < M.rank := q4 M hI ▸ card_pos.2 ⟨p.2, hp2I⟩; omega
  refine (q6 M _).2 ⟨(q3 M _).2 ?_, hcard⟩
  have c := z3 M hCc ((hCiff p.2 hp2).2 hsw) hCsubI
  have w : I ⊆ insert p.2 (insert p.1 (I.erase p.2)) := fun z hz => by
   by_cases h : z = p.2
   · rw [h]; exact mem_insert_self p.2 _
   · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨h, hz⟩))
  have t := zw M w; rw [c, (q3 M I).1 ⟨I, hI, Subset.rfl⟩, q4 M hI] at t
  exact le_antisymm (hcard ▸ z6 M _) (hcard ▸ t)
private theorem gl (M : FinMatroid E) (hE : Fintype.card E = 2 * M.rank) :
   0 < M.bcCount ↔ ∀ S : Finset E, S.card ≤ 2 * M.rk S := by
 constructor
 · intro h S
   obtain ⟨B, hB⟩ := (zh M).1 h; obtain ⟨h1, h2⟩ := mem_filter.1 hB
   have hr1 : (S ∩ B).card ≤ M.rk S := (q3 M _).1 ⟨B, h1, inter_subset_right⟩ ▸
       zw M inter_subset_left
   have hr2 : (S \ B).card ≤ M.rk S := (q3 M _).1 ⟨univ \ B, h2, fun z hz =>
       mem_sdiff.2 ⟨mem_univ z, (mem_sdiff.1 hz).2⟩⟩ ▸
       zw M sdiff_subset
   have := Finset.card_inter_add_card_sdiff S B; omega
 · intro u9
   classical
   obtain ⟨B0, hB0⟩ := M.nonempty
   let U : Finset ℕ := (M.bases ×ˢ M.bases).image (fun p => (p.1 ∪ p.2).card)
   have hf : U.Nonempty := ⟨_, mem_image_of_mem _ (Finset.mk_mem_product hB0 hB0)⟩
   obtain ⟨⟨B1, B2⟩, hp, hm⟩ := mem_image.1 (max'_mem U hf); obtain ⟨hB1, hB2⟩ := mem_product.1 hp
   have u1 : ∀ A1 ∈ M.bases, ∀ A2 ∈ M.bases, (A1 ∪ A2).card ≤ U.max' hf := fun A1 h1 A2 h2 =>
       Finset.le_max' U _ (mem_image_of_mem _ (Finset.mk_mem_product h1 h2))
   by_cases h8 : B1 ∪ B2 = univ
   · have uf := card_union_add_card_inter B1 B2
     rw [h8, card_univ, hE, q4 M hB1, q4 M hB2] at uf
     have hdis : B1 ∩ B2 = ∅ := card_eq_zero.1 (by omega)
     have hg : univ \ B1 = B2 := by
       ext z; have hu := Finset.ext_iff.1 h8 z; have hi := Finset.ext_iff.1 hdis z
       simp only [mem_sdiff, mem_univ, mem_union, mem_inter, notMem_empty] at hu hi ⊢; tauto
     exact (zh M).2 ⟨B1, mem_filter.2 ⟨hB1, hg ▸ hB2⟩⟩
   · exfalso
     obtain ⟨s, hs⟩ : (univ \ (B1 ∪ B2)).Nonempty :=
       nonempty_iff_ne_empty.2 (fun h => h8 (Finset.eq_univ_iff_forall.2 fun z =>
        of_not_not fun hn => notMem_empty z (h ▸ mem_sdiff.2 ⟨mem_univ z, hn⟩)))
     have ua : s ∉ B1 := fun h => (mem_sdiff.1 hs).2 (mem_union_left _ h)
     have ug : s ∉ B2 := fun h => (mem_sdiff.1 hs).2 (mem_union_right _ h)
     let st (B : Finset E) (u v : E) : Prop := u ∉ B ∧ v ∈ B ∧ insert u (B.erase v) ∈ M.bases
     let adj (u v : E) : Prop := st B1 u v ∨ st B2 u v
     let R : Finset E := univ.filter (fun v => ReflTransGen adj s v)
     by_cases hh : ∃ t ∈ R, t ∈ B1 ∩ B2
     · let P (k : ℕ) : Prop :=
        ∃ v : ℕ → E, v 0 = s ∧ (∀ i < k, adj (v i) (v (i + 1))) ∧ v k ∈ B1 ∩ B2
       have h9 : ∃ k, P k := by
        obtain ⟨t, htR, htI⟩ := hh; have u2 : ∀ x, ReflTransGen adj s x →
            ∃ k : ℕ, ∃ v : ℕ → E, v 0 = s ∧ (∀ i < k, adj (v i) (v (i + 1))) ∧ v k = x := by
          intro x hx; induction hx with
          | refl => exact ⟨0, fun _ => s, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, rfl⟩
          | @tail b c _ hbc ih =>
            obtain ⟨k, v, hv0, hvs, hvk⟩ := ih
            refine ⟨k + 1, fun j => if j ≤ k then v j else c, hv0, fun i hi => ?_, by simp⟩
            by_cases hik : i < k
            · simp [Nat.le_of_lt hik, hik, hvs i hik]
            · have he : i = k := by omega
              subst he; simp [hvk, hbc]
        obtain ⟨k, v, hv0, hvs, hvk⟩ := u2 t (mem_filter.1 htR).2; exact ⟨k, v, hv0, hvs, hvk ▸ htI⟩
       let k := Nat.find h9
       have hl : ∀ k' < k, ¬ P k' := fun k' => Nat.find_min h9
       obtain ⟨v, hv0, q, hvk⟩ := Nat.find_spec h9; have ub : 0 < k :=
        Nat.pos_of_ne_zero fun h0 => ua (mem_inter.1 (by change v k ∈ _ at hvk; rwa [h0,
                                                          hv0] at hvk)).1
       have u3 : ∀ j < k, v j ∉ B1 ∩ B2 := fun j hj hI =>
        hl j hj ⟨v, hv0, fun i hi => q i (lt_trans hi hj), hI⟩
       have o : ∀ a b, a + 1 < b → b ≤ k → ¬ adj (v a) (v b) := fun a b hab hbk u7 =>
        hl (a + 1 + (k - b)) (by omega)
          ⟨fun j => if j ≤ a then v j else v (b + (j - a - 1)), by simp [hv0], fun i hi => by
            by_cases h1 : i < a
            · simp [Nat.le_of_lt h1, h1, q i (by omega)]
            · by_cases h2 : i = a
              · simp [h2, u7]
              · have uh : ¬ i ≤ a := by omega
                have ui : ¬ i + 1 ≤ a := by omega
                dsimp only; rw [if_neg uh, if_neg ui,
                 show b + (i + 1 - a - 1) = b + (i - a - 1) + 1 by omega]
                exact q _ (by omega),
            by dsimp only; rw [if_neg (by omega), show b + (a + 1 + (k - b) - a - 1) = k by omega]
               exact hvk⟩
       have l : ∀ a ≤ k, ∀ b ≤ k, v a = v b → a = b := fun a ha b hb hab => by
        have hlt : ∀ x y, x < y → y ≤ k → v x ≠ v y := fun x y hxy hy u8 => by
          by_cases h1 : x + 1 = y
          · rcases q x (by omega) with ⟨hn, hy', _⟩ | ⟨hn, hy', _⟩ <;>
              exact hn (u8.symm ▸ h1 ▸ hy')
          · by_cases uj : y = k
            · exact u3 x (by omega) (u8.symm ▸ uj ▸ hvk)
            · exact o x (y + 1) (by omega) (by omega) (u8 ▸ q y (by omega))
        by_contra uk; exact (lt_or_gt_of_ne uk).elim (fun h => hlt a b h hb hab)
          (fun h => hlt b a h ha hab.symm)
       let tag (i : Fin k) : Bool := if st B1 (v i.1) (v (i.1 + 1)) then true else false
       have h3 : ∀ i : Fin k, st (if tag i then B1 else B2) (v i.1) (v (i.1 + 1)) := fun i => by
        by_cases h : st B1 (v i.1) (v (i.1 + 1))
        · simp [tag, h]
        · simp [tag, h, (q i.1 i.2).resolve_left h]
       let mkPs (b : Bool) : List (E × E) :=
        ((List.finRange k).filter (fun i => tag i == b)).map (fun i => (v i.1, v (i.1 + 1)))
       have h5 : ∀ b : Bool, ((if b then B1 else B2) \ ((mkPs b).map Prod.snd).toFinset) ∪
            ((mkPs b).map Prod.fst).toFinset ∈ M.bases := fun b => by
        let fl := (List.finRange k).filter (fun i => tag i == b)
        have uc : fl.Nodup := (List.nodup_finRange k).filter _
        refine pa3 M (by cases b <;> simp [hB1, hB2]) (mkPs b) ?_ ?_ ?_ ?_
        · rw [List.map_map]
          exact uc.map fun i j h => Fin.ext (l i.1 (by omega) j.1 (by omega) h)
        · rw [List.map_map]
          exact uc.map fun i j h => Fin.ext (by have := l _ (by omega) _ (by omega) h; omega)
        · intro p hp
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
          have htb : tag i = b := beq_iff_eq.1 (List.mem_filter.1 hi).2; simpa [htb] using h3 i
        · intro i j u4 hs'
          have ul := List.pairwise_iff_get.1
            ((List.pairwise_lt_finRange k).filter (fun x => tag x == b))
          let ia := fl.get ⟨i.1, by simpa [mkPs, fl] using i.2⟩
          let jb := fl.get ⟨j.1, by simpa [mkPs, fl] using j.2⟩
          have hlt : ia.1 < jb.1 := ul ⟨i.1, _⟩ ⟨j.1, _⟩ (Fin.mk_lt_mk.2 u4)
          have ud : st (if b then B1 else B2) (v ia.1) (v (ia.1 + 1)) := by
            have um : tag ia = b := beq_iff_eq.1 (List.mem_filter.1 (List.get_mem fl _)).2
            simpa [um] using h3 ia
          have ue : st (if b then B1 else B2) (v jb.1) (v (jb.1 + 1)) := by
            have htb : tag jb = b := beq_iff_eq.1 (List.mem_filter.1 (List.get_mem fl _)).2
            simpa [htb] using h3 jb
          refine o ia.1 (jb.1 + 1) (by omega) (by omega) ?_
          cases b
          · exact inr ⟨ud.1, ue.2.1, by simpa [mkPs, fl, ia, jb] using hs'⟩
          · exact inl ⟨ud.1, ue.2.1, by simpa [mkPs, fl, ia, jb] using hs'⟩
       let out (b : Bool) := ((if b then B1 else B2) \ ((mkPs b).map Prod.snd).toFinset) ∪
          ((mkPs b).map Prod.fst).toFinset
       have hsub : insert s (B1 ∪ B2) ⊆ out true ∪ out false := fun z hz => by
        have ho : ∀ b (i : Fin k), tag i = b → v i.1 ∈ out b := fun b i h =>
          mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2
            ⟨_, List.mem_map.2 ⟨i, List.mem_filter.2
              ⟨List.mem_finRange i, beq_iff_eq.2 h⟩, rfl⟩, rfl⟩))
        have hq : ∀ b w, w ∈ ((mkPs b).map Prod.snd).toFinset →
            ∃ i : Fin k, tag i = b ∧ v (i.1 + 1) = w := fun b w h => by
          obtain ⟨_, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
          exact ⟨i, beq_iff_eq.1 (List.mem_filter.1 hi).2, rfl⟩
        have ht : ∀ b : Bool, z ∈ ((mkPs b).map Prod.snd).toFinset → z ∈ out (!b) := by
          intro b up; obtain ⟨i, hti, rfl⟩ := hq b z up; by_cases hik : i.1 + 1 = k
          · refine mem_union_left _ (mem_sdiff.2 ⟨?_, fun h2 => ?_⟩)
            · rw [hik]; cases b
              · exact (mem_inter.1 hvk).1
              · exact (mem_inter.1 hvk).2
            · obtain ⟨j, htj, hj⟩ := hq (!b) _ h2
              have u4 : j = i := Fin.ext (by have := l _ (by omega) _ (by omega) hj; omega)
              rw [u4, hti] at htj; cases b <;> cases htj
          · let i' : Fin k := ⟨i.1 + 1, by omega⟩
            have ht' : tag i' = !b := by
              have h1 := h3 i; rw [hti] at h1; have h2 := h3 i'; by_cases he : tag i' = b
              · rw [he] at h2; exact (h2.1 h1.2.1).elim
              · cases b <;> cases hc : tag i' <;> simp_all
            exact ho (!b) i' ht'
        have h6 : ∀ b : Bool, out b ⊆ out true ∪ out false := fun b => by
          cases b
          · exact subset_union_right
          · exact subset_union_left
        rcases mem_insert.1 hz with rfl | hzu
        · exact h6 (tag ⟨0, ub⟩) (hv0 ▸ ho _ ⟨0, ub⟩ rfl)
        · rcases mem_union.1 hzu with h1 | h2
          · by_cases hd : z ∈ ((mkPs true).map Prod.snd).toFinset
            · exact h6 false (ht true hd)
            · exact mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨h1, hd⟩))
          · by_cases hd : z ∈ ((mkPs false).map Prod.snd).toFinset
            · exact h6 true (ht false hd)
            · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨h2, hd⟩))
       have hle := card_le_card hsub; rw [card_insert_of_notMem (mem_sdiff.1 hs).2, hm] at hle
       exact Nat.not_lt.2 (u1 _ (h5 true) _ (h5 false)) (Nat.lt_of_succ_le hle)
     · have h7 : ∀ B ∈ M.bases, (∀ u ∈ R, ∀ v, st B u v → v ∈ R) →
          M.rk R = (R ∩ B).card := fun B hB uo => by
        rw [← (q3 M (R ∩ B)).1 ⟨B, hB, inter_subset_right⟩]
        have u5 : ∀ T : Finset E, T ⊆ R \ B → M.rk ((R ∩ B) ∪ T) = M.rk (R ∩ B) := by
          intro T; refine Finset.induction_on T (by simp) fun u A _ ih hsub => ?_
          obtain ⟨huR, huB⟩ := mem_sdiff.1 (hsub (mem_insert_self u A))
          obtain ⟨C, hCc, huC, hw, u0⟩ := jg M hB huB; rw [union_insert, z3 M hCc huC fun v hv => by
            obtain ⟨hvu, hvC⟩ := mem_erase.1 hv; have u6 := (mem_insert.1 (hw hvC)).resolve_left hvu
            exact mem_union_left _ (mem_inter.2 ⟨uo u huR v ⟨huB, u6, (u0 v u6).1 hvC⟩, u6⟩)]
          exact ih fun z hz => hsub (mem_insert_of_mem hz)
        have hu : (R ∩ B) ∪ (R \ B) = R := by ext z; simp; tauto
        have h0 := u5 (R \ B) Subset.rfl; rwa [hu] at h0
       have hr1 := h7 B1 hB1 fun u hu v hsv =>
        mem_filter.2 ⟨mem_univ v, (mem_filter.1 hu).2.tail (inl hsv)⟩
       have hr2 := h7 B2 hB2 fun u hu v hsv =>
        mem_filter.2 ⟨mem_univ v, (mem_filter.1 hu).2.tail (inr hsv)⟩
       have hdis : Disjoint (R ∩ B1) (R ∩ B2) := disjoint_left.2 fun z h1 h2 =>
        hh ⟨z, (mem_inter.1 h1).1, mem_inter.2 ⟨(mem_inter.1 h1).2, (mem_inter.1 h2).2⟩⟩
       have hsub : insert s ((R ∩ B1) ∪ (R ∩ B2)) ⊆ R := fun z hz => by
        rcases mem_insert.1 hz with rfl | h
        · exact mem_filter.2 ⟨mem_univ z, ReflTransGen.refl⟩
        · exact (mem_union.1 h).elim (fun h1 => (mem_inter.1 h1).1) (fun h2 => (mem_inter.1 h2).1)
       have un : s ∉ (R ∩ B1) ∪ (R ∩ B2) := fun h => (mem_union.1 h).elim
        (fun h1 => ua (mem_inter.1 h1).2) (fun h2 => ug (mem_inter.1 h2).2)
       have hle := card_le_card hsub; rw [card_insert_of_notMem un, card_union_of_disjoint hdis,
        ← hr1, ← hr2] at hle
       have := u9 R; omega
private theorem ku (M : FinMatroid E) (hE : Fintype.card E = 2 * M.rank) (hr : 2 ≤ M.rank)
   (hs : M.IsSimple) (hcs : M.IsCosimple)
   (h6 : ∀ S : Finset E, S.Nonempty → S ≠ univ → S.card < 2 * M.rk S)
   {x y : E} (hxy : x ≠ y) :
   0 < (M.cdMinor x y).bcCount := by
 have hx := q5 M hs x; have hy := qc M hcs x y
 have hE' : Fintype.card {z : E // z ≠ x ∧ z ≠ y} = 2 * (M.cdMinor x y).rank := by
   rw [qp hxy, jf M hxy hx hy]; omega
 rw [gl (M.cdMinor x y) hE']
 intro S; by_cases q : S = ∅
 · simp [q]
 · have h7 : S.Nonempty := nonempty_iff_ne_empty.2 q
   let T : Finset E := insert x (S.image Subtype.val)
   have h0 : T.Nonempty := insert_nonempty x _; have t : T ≠ univ := fun h => by
    have h8 : y ∈ T := h ▸ mem_univ y; rcases mem_insert.1 h8 with heq | hyS
    · exact hxy heq.symm
    · obtain ⟨w, _, heq⟩ := mem_image.1 hyS; exact w.2.2 heq
   have hg := h6 T h0 t; have c : x ∉ S.image Subtype.val := fun h => by
    obtain ⟨w, _, heq⟩ := mem_image.1 h; exact w.2.1 heq
   have h1 : T.card = S.card + 1 := by
    rw [card_insert_of_notMem c, card_image_of_injective _ Subtype.val_injective]
   have h9 : M.rk T = (M.cdMinor x y).rk S + 1 := by
    obtain ⟨I, hIS, hIT, hIi, hIc⟩ := qd (M.cdMinor x y) (zz _) (empty_subset S)
    have ha : M.IsIndep (insert x (I.image Subtype.val)) := (ks M hxy hx hy I).1 hIi
    apply le_antisymm
    · obtain ⟨J, hxJ, hJT, hJi, hJc⟩ := qd M hx
         (singleton_subset_iff.2 (mem_insert_self x (S.image Subtype.val)))
      let K : Finset {z : E // z ≠ x ∧ z ≠ y} := S.filter (fun w => w.1 ∈ J)
      have o : insert x (K.image Subtype.val) = J := by
       ext z; simp only [K, mem_insert, mem_image, mem_filter, Subtype.exists]; constructor
       · rintro (rfl | ⟨_, _, ⟨_, l⟩, rfl⟩)
         · exact hxJ (mem_singleton_self _)
         · exact l
       · intro l
         rcases mem_insert.1 (hJT l) with rfl | hzS
         · exact inl rfl
         · obtain ⟨⟨wv, wh⟩, hwS, rfl⟩ := mem_image.1 hzS
           exact inr ⟨wv, wh, ⟨hwS, l⟩, rfl⟩
      have hb : (M.cdMinor x y).IsIndep K := (ks M hxy hx hy K).2 (o ▸ hJi)
      have hf : K.card ≤ (M.cdMinor x y).rk S := Finset.le_sup (f := Finset.card)
       (mem_filter.2 ⟨(qb _ _).2 hb, filter_subset _ S⟩)
      have h2 : x ∉ K.image Subtype.val := fun h => by
       obtain ⟨w, _, heq⟩ := mem_image.1 h; exact w.2.1 heq
      have hh : J.card = K.card + 1 := by
       rw [← o, card_insert_of_notMem h2, card_image_of_injective _ Subtype.val_injective]
      change J.card = M.rk T at hJc; omega
    · have h5 : (insert x (I.image Subtype.val)).card ≤ M.rk T :=
       Finset.le_sup (f := Finset.card) (mem_filter.2 ⟨(qb M _).2 ha,
          insert_subset_insert x (Finset.image_subset_image hIT)⟩)
      have h3 : x ∉ I.image Subtype.val := fun h => by
       obtain ⟨w, _, heq⟩ := mem_image.1 h; exact w.2.1 heq
      rw [card_insert_of_notMem h3, card_image_of_injective _ Subtype.val_injective, hIc] at h5
      exact h5
   omega
end

/-! ### Parallel Doubling, Series Doubling, Tight-Set Factorization, and Triangle Identity -/

section
variable {E : Type*} [DecidableEq E] [Fintype E]
private theorem fm (M : FinMatroid E) {x y : E} (hxy : x ≠ y) (hC : M.IsCircuit {x, y})
  {A : Finset E} (c : x ∉ A) (o : y ∉ A) :
  insert x A ∈ M.bases ↔ insert y A ∈ M.bases := by
 have w : ∀ u v : E, u ≠ v → M.IsCircuit {u, v} → u ∉ A → v ∉ A →
   insert u A ∈ M.bases → insert v A ∈ M.bases := by
  intro u v h5 t h0 h1 hB; rw [q6, q3]; have hcard : (insert v A).card = M.rank := by
   rw [card_insert_of_notMem h1, ← q4 M hB, card_insert_of_notMem h0]
  refine ⟨?_, hcard⟩
  apply le_antisymm (hcard ▸ z6 M _)
  have h2 := z3 M t (mem_insert_self u {v}) (by
   intro z hz; have l : z = v := by
    rcases mem_insert.1 (mem_of_mem_erase hz) with rfl | h
    · exact absurd rfl (ne_of_mem_erase hz)
    · exact mem_singleton.1 h
   rw [l]; exact mem_insert_self v A)
  have q : insert u A ⊆ insert u (insert v A) := insert_subset_insert u (subset_insert v A)
  have h3 : M.rk (insert u A) = M.rank := by
   rw [(q3 M _).1 ⟨_, hB, Subset.rfl⟩, q4 M hB]
  have := zw M q; omega
 exact ⟨w x y hxy hC c o, w y x hxy.symm (by rwa [pair_comm]) o c⟩
private theorem kx
  (M : FinMatroid E) (hr : 2 ≤ M.rank) {x y : E} (hxy : x ≠ y) (hC : M.IsCircuit {x, y}) :
  M.bcCount = 2 * (M.cdMinor x y).bcCount := by
 have hx : M.IsIndep {x} := by
  have h := hC.2 y (by simp); rwa [pair_comm, erase_insert (by simp [hxy.symm])] at h
 have hy : ¬ M.IsCocircuit {y} := fun hK => kj M hC hK
  (by rw [inter_eq_right.2 (by simp), card_singleton])
 have q : ∀ (S : Finset {z : E // z ≠ x ∧ z ≠ y}),
    x ∉ S.image Subtype.val ∧ y ∉ S.image Subtype.val := fun S =>
  ⟨fun h => by obtain ⟨w, _, he⟩ := mem_image.1 h; exact w.2.1 he,
   fun h => by obtain ⟨w, _, he⟩ := mem_image.1 h; exact w.2.2 he⟩
 have t : ∀ A, A ∈ (M.cdMinor x y).bases ↔ insert x (A.image Subtype.val) ∈ M.bases :=
  qr M hxy hx hy
 rw [jv M x, card_bij (fun B _ => univ.filter fun w : {z : E // z ≠ x ∧ z ≠ y} => w.1 ∈ B)
  (fun B hB => by
    obtain ⟨hBm, hxB⟩ := mem_filter.1 hB; obtain ⟨h1, h2⟩ := mem_filter.1 hBm
    have c : y ∉ B := fun h => hC.1 ⟨B, h1, insert_subset_iff.2 ⟨hxB, singleton_subset_iff.2 h⟩⟩
    let A : Finset {z : E // z ≠ x ∧ z ≠ y} := univ.filter (·.1 ∈ B)
    have hA1 : insert x (A.image Subtype.val) = B := by
      ext z; by_cases zx : z = x; · subst zx; simp [hxB]
      by_cases zy : z = y; · subst zy; simp [A, hxy.symm, c]
      simp [A, zx, zy]
    have hA2 : insert y ((univ \ A).image Subtype.val) = univ \ B := by
      ext z; by_cases zx : z = x; · subst zx; simp [hxy, hxB]
      by_cases zy : z = y; · subst zy; simp [c]
      simp [A, zx, zy]
    have o : A ∈ (M.cdMinor x y).bases := (t A).2 (by rwa [hA1])
    have l : univ \ A ∈ (M.cdMinor x y).bases := (t (univ \ A)).2
       ((fm M hxy hC (q _).1 (q _).2).2 (by rwa [hA2]))
    exact show A ∈ (M.cdMinor x y).baseCobase from mem_filter.2 ⟨o, l⟩)
  (fun B1 h₁ B2 h₂ he => Finset.ext fun z => by
    obtain ⟨b1, x1⟩ := mem_filter.1 h₁; obtain ⟨b2, x2⟩ := mem_filter.1 h₂
    by_cases zx : z = x; · subst zx; simp [x1, x2]
    by_cases zy : z = y
    · subst zy; exact iff_of_false (fun h => hC.1 ⟨B1, (mem_filter.1 b1).1,
        insert_subset_iff.2 ⟨x1, singleton_subset_iff.2 h⟩⟩)
       (fun h => hC.1 ⟨B2, (mem_filter.1 b2).1, insert_subset_iff.2 ⟨x2, singleton_subset_iff.2 h⟩⟩)
    · simpa using Finset.ext_iff.1 he ⟨z, zx, zy⟩)
  (fun A hA => by
    obtain ⟨hA1, hA2⟩ := mem_filter.1 hA; have h1 := (t A).1 hA1; have h2' := (t (univ \ A)).1 hA2
    have h2 := (fm M hxy hC (q _).1 (q _).2).1 h2'
    have hc : univ \ insert x (A.image Subtype.val) = insert y ((univ \ A).image Subtype.val) := by
      ext z; by_cases zx : z = x; · subst zx; simp [hxy]
      by_cases zy : z = y <;> simp [zx, zy, hxy.symm]
    exact ⟨insert x (A.image Subtype.val), mem_filter.2
      ⟨mem_filter.2 ⟨h1, hc.symm ▸ h2⟩, mem_insert_self x _⟩,
      Finset.ext fun w => by simp [w.2.1, Subtype.val_injective.eq_iff]⟩)]
 refine (qn (M.cdMinor x y) ?_).symm
 have h0 : 3 ≤ Fintype.card E := by
  have := pac M; by_cases h2 : Fintype.card E = 2
  · obtain ⟨B, hB⟩ := M.nonempty
    exact (hC.1 ⟨B, hB, (eq_univ_of_card B (by have := q4 M hB; omega)) ▸ subset_univ _⟩).elim
  · omega
 have := qp hxy; omega
private theorem gj (M : FinMatroid E) (hE : Fintype.card E = 2 * M.rank) (hr : 2 ≤ M.rank)
  {x y : E} (hxy : x ≠ y) (hK : M.IsCocircuit {x, y}) :
  M.bcCount = 2 * (M.cdMinor x y).bcCount := by
 have q : 2 ≤ M.dual.rank := by rw [gx, hE]; omega
 rw [← ki M, kx M.dual q hxy.symm (pair_comm x y ▸ hK), ← ki (M.cdMinor x y)]
 have hx : M.IsIndep {x} := of_not_not fun h => kj M
  ⟨h, fun z hz => by rw [mem_singleton.1 hz, erase_singleton]; exact zz M⟩
  hK (by rw [inter_eq_left.2 (by simp), card_singleton])
 have hy : ¬ M.IsCocircuit {y} := fun h1 => fi M.dual h1 hK
  (Finset.ssubset_iff_subset_ne.2 ⟨by simp, fun h => by
   have := congrArg Finset.card h; simp [card_pair hxy] at this⟩)
 have t : M.dual.IsIndep {y} := by
  have h := hK.2 x (by simp); rwa [erase_insert (by simp [hxy])] at h
 have c : ¬ M.dual.IsCocircuit {x} := fun h1 => by
  rw [FinMatroid.IsCocircuit, g2] at h1; exact h1.1 hx
 refine congrArg (2 * ·) (qi ⟨subtypeEquivRight fun _ => and_comm, fun B => ?_⟩)
 rw [q9, qr M hxy hx hy, qr M.dual hxy.symm t c, q9]
 refine Eq.to_iff (congrArg (· ∈ M.bases) (Finset.ext fun z => ?_))
 by_cases zx : z = x; · subst zx; simp [hxy]
 by_cases zy : z = y; · subst zy; simp [hxy.symm]
 simp only [mem_insert, zx, zy, false_or, mem_image, mem_sdiff, mem_univ, true_and, mem_map_equiv]
 exact ⟨fun h => ⟨⟨z, zx, zy⟩, fun hb => h ⟨⟨z, zy, zx⟩, hb, rfl⟩, rfl⟩,
  fun ⟨w, hw, he⟩ ⟨u, hu, hu'⟩ => hw (by
   have : (subtypeEquivRight fun _ => and_comm).symm w = u := Subtype.ext (he.trans hu'.symm)
   exact this.symm ▸ hu)⟩
private theorem fr
  (M : FinMatroid E) (hcs : M.IsCosimple) {x y : E} (hxy : x ≠ y) (hC : M.IsCircuit {x, y}) :
  (M.cdMinor x y).IsCosimple := by
 have hx : M.IsIndep {x} := by
  have h := hC.2 y (by simp); rwa [pair_comm, erase_insert (by simp [hxy.symm])] at h
 intro K hK; let K' := K.image Subtype.val
 have t : ¬ M.dual.IsIndep (insert y K') := fun ⟨Bd, h5, q⟩ => by
  let B0 := univ \ Bd; have o : B0 ∈ M.bases := (q9 M Bd).1 h5
  have h0 : y ∉ B0 := fun h => (mem_sdiff.1 h).2 (q (mem_insert_self y K'))
  obtain ⟨B1, hB1, hx1, hsub1⟩ : ∃ B1 ∈ M.bases, x ∈ B1 ∧ B1.erase x ⊆ B0 := by
   by_cases l : x ∈ B0; · exact ⟨B0, o, l, erase_subset x B0⟩
   obtain ⟨C0, hC0, _, hCs, hCi⟩ := jg M o l
   obtain ⟨z, hzC, hzx⟩ : ∃ z ∈ C0, z ≠ x := of_not_not fun h6 => hC0.1 (zm M hx fun w hw =>
      mem_singleton.2 (of_not_not fun h => h6 ⟨w, hw, h⟩))
   have h1 := (mem_insert.1 (hCs hzC)).resolve_left hzx
   exact ⟨_, (hCi z h1).1 hzC, mem_insert_self x _, fun w hw =>
     mem_of_mem_erase ((mem_insert.1 (mem_of_mem_erase hw)).resolve_left (ne_of_mem_erase hw))⟩
  let A : Finset {z : E // z ≠ x ∧ z ≠ y} := univ.filter (·.1 ∈ B1)
  have c : insert x (A.image Subtype.val) = B1 := by
   ext z; by_cases zx : z = x; · subst zx; simp [hx1]
   by_cases zy : z = y
   · subst zy; simp [A, zx, show z ∉ B1 from fun h => h0 (hsub1 (mem_erase.2 ⟨zx, h⟩))]
   · simp [A, zx, zy]
  exact hK.1 ⟨univ \ A, (q9 _ _).2 ((Finset.sdiff_sdiff_eq_self
   (subset_univ A)).symm ▸ (qg M hxy hx (qc M hcs x y) A).2
     (c ▸ hB1)), fun w hw => mem_sdiff.2 ⟨mem_univ w, fun hA =>
   (mem_sdiff.1 (hsub1 (mem_erase.2 ⟨w.2.1, (mem_filter.1 hA).2⟩))).2
     (q (mem_insert_of_mem (mem_image_of_mem _ hw)))⟩⟩
 obtain ⟨D, hDs, hDc⟩ := zg M.dual t
 have h2 : x ∉ D := fun h => (mem_insert.1 (hDs h)).elim hxy fun h' => by
  obtain ⟨w, _, he⟩ := mem_image.1 h'; exact w.2.1 he
 have h3 : y ∉ D := fun h => kj M hC hDc (by
  rw [show ({x, y} : Finset E) ∩ D = {y} by
   ext z; by_cases zx : z = x; · subst zx; simp [h2, hxy]
   by_cases zy : z = y <;> simp [zx, zy, h], card_singleton])
 exact (hcs D hDc).trans ((card_le_card fun z hz =>
  (mem_insert.1 (hDs hz)).resolve_left fun h => h3 (h ▸ hz)).trans_eq
   (card_image_of_injective K Subtype.val_injective))
private theorem c7 (M : FinMatroid E) {S : Finset E} (t : S.Nonempty) (h7 : S ≠ univ)
  (c : S.card = 2 * M.rk S) :
  M.bcCount = 2 * (M.restrict S).bcCount * (M.contract S).bcCount := by
 obtain ⟨z1, hz1⟩ := t; obtain ⟨z2, _, hz2⟩ := exists_of_ssubset (ssubset_univ_iff.2 h7)
 have h1 := qn M (card_pos_iff.2 ⟨z1⟩); have h2 := qn (M.restrict S) (card_pos_iff.2 ⟨⟨z1, hz1⟩⟩)
 have h3 := qn (M.contract S) (card_pos_iff.2 ⟨⟨z2, hz2⟩⟩)
 have h8 : ∀ D ∈ M.bases, (D ∩ S).card = M.rk S →
   ∀ I ⊆ S, M.IsIndep I → I.card = M.rk S → D \ S ∪ I ∈ M.bases :=
  fun D hD hf I h5 hg h6 => by
   have hc : (D \ S ∪ I).card = M.rank := by
    rw [card_union_of_disjoint (disjoint_left.2 fun _ a b =>
     (mem_sdiff.1 a).2 (h5 b)), h6, ← hf, card_sdiff_add_card_inter,
     q4 M hD]
   refine (q6 M _).2 ⟨(q3 M _).2 (le_antisymm (hc ▸ z6 M _) ?_), hc⟩
   have := fv M (D \ S ∪ I) S
   have h9 := zw M (Finset.subset_inter (subset_union_right (s₁ := D \ S)) h5)
   have ha := zw M (show D ⊆ (D \ S ∪ I) ∪ S from fun z hz => if zs : z ∈ S then
    mem_union_right _ zs else mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨hz, zs⟩)))
   rw [(q3 M I).1 hg, h6] at h9; rw [(q3 M D).1 ⟨D, hD, Subset.rfl⟩, q4 M hD] at ha; omega
 have o : M.baseCobase.card = (M.restrict S).baseCobase.card * (M.contract S).baseCobase.card := by
  rw [← card_product]; refine card_bij (fun B _ => (univ.filter fun x : S => x.1 ∈ B,
    univ.filter fun x : {x : E // x ∉ S} => x.1 ∈ B))
   (fun B hB => by
    obtain ⟨b1, b2⟩ := mem_filter.1 hB; have l : ∀ D ∈ M.bases, (D ∩ S).card ≤ M.rk S := fun D hD =>
     (q3 M _).1 ⟨D, hD, inter_subset_left⟩ ▸ zw M inter_subset_right
    have hs : (B ∩ S).card + ((univ \ B) ∩ S).card = S.card := by
     rw [show (univ \ B) ∩ S = S \ B from Finset.ext fun z => by simp [and_comm],
       inter_comm B S, add_comm, card_sdiff_add_card_inter]
    have l1 := l B b1; have l2 := l _ b2
    have q : ∀ (D : Finset E) (hd : D ∈ M.bases), (D ∩ S).card = M.rk S →
       (univ.filter fun x : S => x.1 ∈ D) ∈ (M.restrict S).bases ∧
       (univ.filter fun x : {x : E // x ∉ S} => x.1 ∈ D) ∈ (M.contract S).bases :=
     fun D hd hc => by
       have i1 : (univ.filter fun x : S => x.1 ∈ D).image Subtype.val = D ∩ S := by
        ext z; simp [and_comm]
       have i2 : (univ.filter fun x : {x : E // x ∉ S} => x.1 ∈ D).image Subtype.val =
         D \ S := by ext z; simp [and_comm]
       exact ⟨(qk M S _).2 ⟨i1.symm ▸ ⟨D, hd, inter_subset_left⟩,
        (card_image_of_injective _ Subtype.val_injective).symm.trans (i1.symm ▸ hc)⟩,
        (ko M S _).2 (i2.symm ▸ h8 D hd hc)⟩
    obtain ⟨r1, c1⟩ := q B b1 (by omega)
    obtain ⟨r2, c2⟩ := q (univ \ B) b2 (by omega)
    exact mem_product.2 ⟨mem_filter.2 ⟨r1, by convert r2 using 1; ext x; simp⟩,
      mem_filter.2 ⟨c1, by convert c2 using 1; ext x; simp⟩⟩)
   (fun B1 _ B2 _ he => Finset.ext fun z => if zs : z ∈ S then by
     simpa using Finset.ext_iff.1 (mk.inj he).1 ⟨z, zs⟩
    else by simpa using Finset.ext_iff.1 (mk.inj he).2 ⟨z, zs⟩)
   fun ⟨A1, A2⟩ hp => by
    obtain ⟨hA1, hA2⟩ := mem_product.1 hp; have h0 : ∀ (X : Finset S) (Y : Finset {x : E // x ∉ S}),
       X ∈ (M.restrict S).bases → Y ∈ (M.contract S).bases →
       Y.image Subtype.val ∪ X.image Subtype.val ∈ M.bases := fun X Y hX hY => by
     obtain ⟨hi, hc⟩ := (qk M S X).1 hX; exact (ko M S Y).1 hY _ (fun _ h => by
       obtain ⟨w, _, rfl⟩ := mem_image.1 h; exact w.2) hi
       ((card_image_of_injective _ Subtype.val_injective).trans hc)
    let B := A2.image Subtype.val ∪ A1.image Subtype.val
    have hb : univ \ B = (univ \ A2).image Subtype.val ∪ (univ \ A1).image Subtype.val := by
     ext z; by_cases zs : z ∈ S <;> simp [B, zs]
    exact ⟨B, mem_filter.2 ⟨h0 _ _ (mem_filter.1 hA1).1
       (mem_filter.1 hA2).1, hb ▸ h0 _ _ (mem_filter.1 hA1).2
       (mem_filter.1 hA2).2⟩,
     Prod.ext (Finset.ext fun w => by
        simp only [B, mem_filter, mem_univ, true_and, mem_union, mem_image]; exact ⟨fun h => by
          obtain ⟨x, hx, e⟩ := h.resolve_left fun ⟨x, _, e⟩ => x.2 (e ▸ w.2)
          exact Subtype.ext e ▸ hx,
         fun h => inr ⟨w, h, rfl⟩⟩)
       (Finset.ext fun w => by
        simp only [B, mem_filter, mem_univ, true_and, mem_union, mem_image]; exact ⟨fun h => by
          obtain ⟨x, hx, e⟩ := h.resolve_right fun ⟨x, _, e⟩ => w.2 (e ▸ x.2)
          exact Subtype.ext e ▸ hx,
         fun h => inl ⟨w, h, rfl⟩⟩)⟩
 have : 2 * M.bcCount = 2 * (2 * (M.restrict S).bcCount * (M.contract S).bcCount) := by
  rw [h1, o, ← h2, ← h3]; ring
 omega
private theorem kw (M : FinMatroid E) (_hr : 2 ≤ M.rank) (hs : M.IsSimple) (hcs : M.IsCosimple)
  {a b c : E} (q : a ≠ b) (t : b ≠ c) (h5 : c ≠ a) (hT : M.IsCircuit {a, b, c}) :
  (M.cdMinor a b).bcCount = (M.baseCobase.filter fun B => a ∉ B ∧ b ∈ B ∧ c ∈ B).card := by
 have ha := q5 M hs a; have hb := qc M hcs a b
 have o : ∀ X, a ∉ X → b ∉ X → c ∈ X → (insert a X ∈ M.bases ↔ insert b X ∈ M.bases) :=
  fun X h0 h3 hcX => by
   have hd : ∀ u v, M.IsCircuit {u, v, c} → u ∉ X → v ∉ X →
      insert u X ∈ M.bases → insert v X ∈ M.bases := fun u v hC hu hv hB => by
    have hc : (insert v X).card = M.rank := by
      rw [card_insert_of_notMem hv, ← q4 M hB, card_insert_of_notMem hu]
    refine (q6 M _).2 ⟨(q3 M _).2 (le_antisymm (hc ▸ z6 M _) ?_), hc⟩
    have := z3 M hC (mem_insert_self u _) (S := insert v X) fun z hz => by
       have h1 := ne_of_mem_erase hz; have h2 := mem_of_mem_erase hz
       simp only [mem_insert, mem_singleton] at h2 ⊢
       rcases h2 with rfl | rfl | rfl; exacts [(h1 rfl).elim, inl rfl, inr hcX]
    have := ((q3 M _).1 ⟨_, hB, Subset.rfl⟩).trans (q4 M hB)
    have := zw M (insert_subset_insert u (subset_insert v X)); omega
   exact ⟨hd a b hT h0 h3, hd b a (by convert hT using 1; ext z; simp [or_left_comm]) h3 h0⟩
 rw [jv (M.cdMinor a b) ⟨c, h5, t.symm⟩]
 refine card_bij (fun A _ => insert b (A.image Subtype.val)) (fun A hA => by
   obtain ⟨hAm, hcA⟩ := mem_filter.1 hA; have h1 := (qg M q ha hb A).1 (mem_filter.1 hAm).1
   have h2 := (qg M q ha hb _).1 (mem_filter.1 hAm).2
   have l : a ∉ A.image Subtype.val := fun h => by
    obtain ⟨w, _, e⟩ := mem_image.1 h; exact w.2.1 e
   have h6 : b ∉ A.image Subtype.val := fun h => by
    obtain ⟨w, _, e⟩ := mem_image.1 h; exact w.2.2 e
   have hc : univ \ insert b (A.image Subtype.val) = insert a ((univ \ A).image Subtype.val) := by
    ext z; by_cases za : z = a; · subst za; simp [q]
    by_cases zb : z = b <;> simp [za, zb, q.symm]
   exact mem_filter.2 ⟨mem_filter.2 ⟨(o _ l h6 (mem_image_of_mem _ hcA)).1 h1, hc ▸ h2⟩,
    by simp [q, l], mem_insert_self b _,
    mem_insert_of_mem (mem_image_of_mem _ hcA)⟩)
  (fun A1 _ A2 _ he => Finset.ext fun w => by simpa [w.2.1, w.2.2] using Finset.ext_iff.1 he w.1)
  fun B hB => by
   obtain ⟨hBm, haB, hbB, hcB⟩ := mem_filter.1 hB; obtain ⟨h1, h2⟩ := mem_filter.1 hBm
   let A : Finset {z : E // z ≠ a ∧ z ≠ b} := univ.filter (·.1 ∈ B)
   have hi : A.image Subtype.val = B.erase b := by
    ext z; by_cases za : z = a; · subst za; simp [A, haB]
    by_cases zb : z = b <;> simp [A, za, zb]
   have hc : insert a ((univ \ A).image Subtype.val) = univ \ B := by
    ext z; by_cases za : z = a; · subst za; simp [haB]
    by_cases zb : z = b; · subst zb; simp [A, q.symm, hbB]
    simp [A, za, zb]
   exact ⟨A, mem_filter.2 ⟨mem_filter.2 ⟨(qg M q ha hb A).2 ((o _ (by simp [hi, haB]) (by simp [hi])
      (hi.symm ▸ mem_erase.2 ⟨t.symm, hcB⟩)).2 (by rwa [hi, insert_erase hbB])),
     (qg M q ha hb _).2 (hc.symm ▸ h2)⟩, by simp [A, hcB]⟩,
    by rw [hi, insert_erase hbB]⟩
private theorem gu (M : FinMatroid E) (hr : 2 ≤ M.rank) (hs : M.IsSimple) (hcs : M.IsCosimple)
  {a b c : E} (w : a ≠ b) (q : b ≠ c) (t : c ≠ a) (hT : M.IsCircuit {a, b, c}) :
  (M.cdMinor a b).bcCount = (M.cdMinor a c).bcCount := by
 rw [kw M hr hs hcs w q t hT, kw M hr hs hcs t.symm q.symm w.symm
   (by convert hT using 1; ext z; simp [or_comm])]
 congr 1; ext B; simp [and_assoc, and_comm]
private theorem gw (M : FinMatroid E) (hr : 2 ≤ M.rank) (hs : M.IsSimple) (hcs : M.IsCosimple)
  {a b c : E} (q : a ≠ b) (t : b ≠ c) (o : c ≠ a) (hT : M.IsCircuit {a, b, c}) :
  M.bcCount = (M.cdMinor a b).bcCount + (M.cdMinor b c).bcCount + (M.cdMinor c a).bcCount := by
 rw [kw M hr hs hcs q t o hT, kw M hr hs hcs t o q
   (by convert hT using 1; ext z; simp [or_comm, or_left_comm]),
  kw M hr hs hcs o q t (by convert hT using 1; ext z; simp [or_comm, or_left_comm])]
 let P2 : Finset E → Prop := fun B =>
  a ∉ B ∧ b ∈ B ∧ c ∈ B ∨ b ∉ B ∧ c ∈ B ∧ a ∈ B ∨ c ∉ B ∧ a ∈ B ∧ b ∈ B
 let S2 := M.baseCobase.filter P2
 have h7 : S2.card = (M.baseCobase.filter fun B => a ∉ B ∧ b ∈ B ∧ c ∈ B).card +
   (M.baseCobase.filter fun B => b ∉ B ∧ c ∈ B ∧ a ∈ B).card +
   (M.baseCobase.filter fun B => c ∉ B ∧ a ∈ B ∧ b ∈ B).card := by
  rw [← card_union_of_disjoint (disjoint_left.2 fun _ h1 h2 =>
    (mem_filter.1 h1).2.1 (mem_filter.1 h2).2.2.2),
   ← card_union_of_disjoint (disjoint_left.2 fun _ h6 h3 => (mem_union.1 h6).elim
     (fun h1 => (mem_filter.1 h3).2.1 (mem_filter.1 h1).2.2.2)
     fun h2 => (mem_filter.1 h3).2.1 (mem_filter.1 h2).2.2.1)]
  congr 1; ext B; simp only [S2, P2, mem_union, mem_filter]; tauto
 have w := card_filter_add_card_filter_not (s := M.baseCobase) P2
 have h5 : (M.baseCobase.filter fun B => ¬ P2 B).card = S2.card := card_bij (fun B _ => univ \ B)
   (fun B hB => by
    obtain ⟨hBm, hn⟩ := mem_filter.1 hB; obtain ⟨b1, b2⟩ := mem_filter.1 hBm
    have l : ∀ D ∈ M.bases, ¬ (a ∈ D ∧ b ∈ D ∧ c ∈ D) := fun D hD ⟨ha, hb, hc⟩ =>
     hT.1 ⟨D, hD, fun z hz => by
      rcases mem_insert.1 hz with rfl | h1; · assumption
      rcases mem_insert.1 h1 with rfl | h2; · assumption
      rw [mem_singleton.1 h2]; assumption⟩
    have h1 := l B b1; have h2 := l _ b2; simp only [mem_sdiff, mem_univ, true_and] at h2
    refine mem_filter.2 ⟨mem_filter.2
     ⟨b2, (Finset.sdiff_sdiff_eq_self (subset_univ B)).symm ▸ b1⟩, ?_⟩
    dsimp only [P2] at hn ⊢
    by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;> by_cases hc : c ∈ B <;> simp_all)
   (fun A _ B _ h => by
    rw [← Finset.sdiff_sdiff_eq_self (subset_univ A), h,
     Finset.sdiff_sdiff_eq_self (subset_univ B)])
   fun B hB => by
    obtain ⟨hBm, hp⟩ := mem_filter.1 hB; obtain ⟨b1, b2⟩ := mem_filter.1 hBm
    have h0 := Finset.sdiff_sdiff_eq_self (subset_univ B)
    exact ⟨univ \ B, mem_filter.2 ⟨mem_filter.2 ⟨b2, h0.symm ▸ b1⟩,
     by dsimp only [P2] at hp ⊢; simp only [mem_sdiff, mem_univ, true_and]; tauto⟩, h0⟩
 have := qn M (card_pos_iff.2 ⟨a⟩); change S2.card + _ = _ at w; omega
end

/-! ## Section 3: Lorentzian Basis Polynomials and Universal Base-Cobase Minor Log-Concavity -/

section
variable {E : Type*} [DecidableEq E] [Fintype E]
private def cx {α : Type*} [Fintype α] (H : Matrix α α ℝ) : Prop :=
 ∀ u w : α → ℝ, 0 < dotProduct w (H.mulVec w) →
  dotProduct u (H.mulVec u) * dotProduct w (H.mulVec w) ≤ (dotProduct u (H.mulVec w)) ^ 2
private def qu {α : Type*} [DecidableEq α] : List (α → ℝ) → (α → ℝ) → Finset α → ℝ
 | [], x, S => ∏ e ∈ S, x e
 | v :: vs, x, S => ∑ a ∈ S, v a * qu vs x (S.erase a)
private def kk {α : Type*} [DecidableEq α] [Fintype α]
  (N : FinMatroid α) (vs : List (α → ℝ)) (x : α → ℝ) : Matrix α α ℝ :=
 fun j k => if j = k then 0 else
  ∑ B ∈ N.bases.filter (fun B => j ∈ B ∧ k ∈ B), qu vs x ((B.erase j).erase k)
private theorem g1 {α : Type*} [DecidableEq α] : ∀ (vs : List (α → ℝ)) (x : α → ℝ) (S : Finset α),
   (∀ v ∈ vs, ∀ a : α, 0 ≤ v a) → (∀ a : α, 0 ≤ x a) → 0 ≤ qu vs x S
 | [], _, _, _, hx => Finset.prod_nonneg (fun a _ => hx a)
 | v :: vs, x, S, hvs, hx => sum_nonneg (fun a _ => mul_nonneg (hvs v List.mem_cons_self a)
    (g1 vs x (S.erase a) (fun u hu => hvs u (List.mem_cons_of_mem v hu)) hx))
private theorem cg {α : Type*} [DecidableEq α] : ∀ (vs : List (α → ℝ)) (x : α → ℝ) (S : Finset α),
   vs.length ≤ S.card →
   (∀ v ∈ vs, ∀ a : α, 0 < v a) → (∀ a : α, 0 < x a) → 0 < qu vs x S
 | [], _, _, _, _, hx => Finset.prod_pos (fun a _ => hx a)
 | v :: vs, x, S, hlen, hvs, hx => by
  have hSne : S.Nonempty := card_pos.1 (by simp at hlen; omega)
  obtain ⟨a0, ha0⟩ := hSne
  refine sum_pos' (fun a _ => le_of_lt (mul_pos (hvs v List.mem_cons_self a) (cg vs x (S.erase a)
    (by rw [card_erase_of_mem ‹a ∈ S›]; simp at hlen; omega)
    (fun u hu => hvs u (List.mem_cons_of_mem v hu)) hx))) ⟨a0, ha0, ?_⟩
  exact mul_pos (hvs v List.mem_cons_self a0) (cg vs x (S.erase a0)
    (by rw [card_erase_of_mem ha0]; simp at hlen; omega)
    (fun u hu => hvs u (List.mem_cons_of_mem v hu)) hx)
private theorem fd {α : Type*} [DecidableEq α] : ∀ (vs : List (α → ℝ)) (x : α → ℝ) (S : Finset α),
   vs.length ≤ S.card →
   ∑ i ∈ S, x i * qu vs x (S.erase i) = ((S.card - vs.length : ℕ) : ℝ) * qu vs x S
 | [], x, S, _ => by
  simp only [qu, List.length_nil, Nat.sub_zero]
  rw [sum_congr rfl (fun i hi => Finset.mul_prod_erase S x hi), sum_const, nsmul_eq_mul]
 | v :: vs, x, S, hlen => by
  have hlen' : vs.length + 1 ≤ S.card := hlen; simp only [qu, List.length_cons]
  have hlhs : ∑ i ∈ S, x i * ∑ a ∈ S.erase i, v a * qu vs x ((S.erase i).erase a) =
     ∑ a ∈ S, v a * ∑ i ∈ S.erase a, x i * qu vs x ((S.erase a).erase i) := by
   simp_rw [mul_sum]
   rw [Finset.sum_sigma', Finset.sum_sigma']; refine sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
   · rintro ⟨i, a⟩ hp
     simp only [mem_sigma, mem_erase] at hp ⊢; exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩
   · rintro ⟨i1, a1⟩ _ ⟨i2, a2⟩ _ h
     cases h; rfl
   · rintro ⟨a, i⟩ hp
     simp only [mem_sigma, mem_erase] at hp ⊢; exact ⟨⟨i, a⟩, ⟨hp.2.2, hp.2.1.symm, hp.1⟩, rfl⟩
   · rintro ⟨i, a⟩ _
     rw [erase_right_comm]; ring
  rw [hlhs]; have w : ∀ a ∈ S, v a * ∑ i ∈ S.erase a, x i * qu vs x ((S.erase a).erase i) =
     ((S.card - (vs.length + 1) : ℕ) : ℝ) * (v a * qu vs x (S.erase a)) := by
   intro a ha; have hcard : (S.erase a).card = S.card - 1 := card_erase_of_mem ha
   rw [fd vs x (S.erase a) (by omega), hcard,
      show S.card - 1 - vs.length = S.card - (vs.length + 1) by omega]
   ring
  rw [sum_congr rfl w, ← mul_sum]
private theorem gv {α : Type*} [DecidableEq α] : ∀ (vs : List (α → ℝ)) (x y : α → ℝ) (S : Finset α),
   vs.length = S.card → qu vs x S = qu vs y S
 | [], _, _, S, h => by
  rw [card_eq_zero.1 h.symm]; simp [qu]
 | v :: vs, x, y, S, h => by
  simp only [qu]; refine sum_congr rfl (fun a ha => ?_)
  rw [gv vs x y (S.erase a) (by rw [card_erase_of_mem ha]; simp at h; omega)]
private theorem pah {α : Type*} [DecidableEq α]
  (v : α → ℝ) (vs : List (α → ℝ)) (x : α → ℝ) (S : Finset α)
  (h : (v :: vs).length = S.card) :
  qu (v :: vs) x S = qu vs v S := by
 simp only [qu]; have h1 : ∀ a ∈ S, v a * qu vs x (S.erase a) = v a * qu vs v (S.erase a) := by
  intro a ha; rw [gv vs x v (S.erase a) (by rw [card_erase_of_mem ha]; simp at h; omega)]
 rw [sum_congr rfl h1, fd vs v S (by simp at h; omega)]
 have w : S.card - vs.length = 1 := by simp at h; omega
 rw [w]; simp
private theorem pa7 {α : Type*} [DecidableEq α] [Fintype α]
   (N : FinMatroid α) (vs : List (α → ℝ)) (x : α → ℝ) :
   (kk N vs x).IsSymm := by
 ext j k; simp only [Matrix.transpose_apply, kk]; by_cases w : j = k
 · subst w; simp
 · have q : k ≠ j := Ne.symm w
   simp only [w, q, ↓reduceIte]; refine sum_congr (by ext B; simp [and_comm]) (fun B _ => ?_)
   rw [erase_right_comm]
private theorem pau {ι : Type*} (S : Finset ι) (u0 w0 : ℝ) (a b : ι → ℝ)
   (hw : ∑ i ∈ S, b i ^ 2 < w0 ^ 2) :
   (u0 ^ 2 - ∑ i ∈ S, a i ^ 2) * (w0 ^ 2 - ∑ i ∈ S, b i ^ 2) ≤
    (u0 * w0 - ∑ i ∈ S, a i * b i) ^ 2 := by
 by_cases hu : u0 ^ 2 - ∑ i ∈ S, a i ^ 2 ≤ 0
 · exact (mul_nonpos_of_nonpos_of_nonneg hu (by linarith)).trans (sq_nonneg _)
 set sa := ∑ i ∈ S, a i ^ 2; set sb := ∑ i ∈ S, b i ^ 2; set sab := ∑ i ∈ S, a i * b i
 have w : 0 ≤ sa := sum_nonneg fun _ _ => sq_nonneg _
 have q : 0 ≤ sb := sum_nonneg fun _ _ => sq_nonneg _
 have hcs : |sab| ≤ sqrt sa * sqrt sb := by
   rw [← Real.sqrt_mul w, ← Real.sqrt_sq_eq_abs]
   exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq S a b)
 have h1 : sqrt sa ≤ |u0| := Real.sqrt_sq_eq_abs u0 ▸ Real.sqrt_le_sqrt (by linarith)
 have h2 : sqrt sb ≤ |w0| := Real.sqrt_sq_eq_abs w0 ▸ Real.sqrt_le_sqrt (by linarith)
 have t : 0 ≤ |u0 * w0| - sqrt sa * sqrt sb := by
   rw [abs_mul]; exact sub_nonneg.2 (mul_le_mul h1 h2 (sqrt_nonneg _) (abs_nonneg _))
 have o : (|u0 * w0| - sqrt sa * sqrt sb) ^ 2 ≤ (u0 * w0 - sab) ^ 2 := by
   have l : |u0 * w0| - |sab| ≤ |u0 * w0 - sab| := abs_sub_abs_le_abs_sub (u0 * w0) sab
   have := mul_self_le_mul_self t (by linarith [hcs])
   rwa [← sq, ← sq, sq_abs] at this
 have c : (|u0| * |w0| - sqrt sa * sqrt sb) ^ 2 -
    (|u0| ^ 2 - sqrt sa ^ 2) * (|w0| ^ 2 - sqrt sb ^ 2) =
    (|u0| * sqrt sb - |w0| * sqrt sa) ^ 2 := by ring
 rw [sq_abs, sq_abs, sq_sqrt w, sq_sqrt q, ← abs_mul] at c
 linarith [sq_nonneg (|u0| * sqrt sb - |w0| * sqrt sa)]
private theorem pa5 {α : Type*} [DecidableEq α] [Fintype α]
  (N : FinMatroid α) (hr : N.rank = 2) (x : α → ℝ) : cx (kk N [] x) := by
 have hH : ∀ j k, kk N [] x j k = if ({j, k} : Finset α) ∈ N.bases then 1 else 0 := by
  intro j k; simp only [kk]; by_cases l : j = k
  · subst l; simp [show ({j} : Finset α) ∉ N.bases from fun h => by
      have := q4 N h; simp [hr] at this]
  · simp only [l, ↓reduceIte]
    have t : ∀ {B}, B ∈ N.bases → j ∈ B → k ∈ B → B = {j, k} := fun hB hj hk =>
      (eq_of_subset_of_card_le (insert_subset_iff.2 ⟨hj,
       singleton_subset_iff.2 hk⟩) (by rw [q4 N hB, hr, card_pair l])).symm
    by_cases hb : ({j, k} : Finset α) ∈ N.bases
    · rw [show N.bases.filter (fun B => j ∈ B ∧ k ∈ B) = {{j, k}} from
       eq_singleton_iff_unique_mem.2 ⟨by simp [hb], fun B h => by
        obtain ⟨hB, hj, hk⟩ := mem_filter.1 h; exact t hB hj hk⟩,
       sum_singleton, show (({j, k} : Finset α).erase j).erase k = ∅ by
        rw [erase_insert (by simp [l]), erase_singleton]]
      simp [qu, hb]
    · rw [if_neg hb, sum_eq_zero fun B hB => by
       obtain ⟨m, hj, hk⟩ := mem_filter.1 hB; exact (hb (t m hj hk ▸ m)).elim]
 classical
 let L : Finset α := univ.filter fun a => N.IsIndep {a}
 have h0 : ∀ {a}, a ∈ L ↔ N.IsIndep {a} := fun {a} => mem_filter.trans (and_iff_right (mem_univ a))
 have h8 : ∀ a, ({a, a} : Finset α) ∉ N.bases := fun a h => by
  have := q4 N h; simp [hr] at this
 have h9 : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ({a, b} : Finset α) ∉ N.bases →
    ({b, c} : Finset α) ∉ N.bases → ({a, c} : Finset α) ∉ N.bases := by
  intro a ha b hb c hc hab hf h3; by_cases e1 : a = b; · exact hf (e1 ▸ h3)
  by_cases e2 : b = c; · exact hab (e2.symm ▸ h3)
  by_cases e3 : a = c; · exact h8 a (e3 ▸ h3)
  have hC : ∀ {p q : α}, p ≠ q → p ∈ L → q ∈ L → ({p, q} : Finset α) ∉ N.bases →
      N.IsCircuit {p, q} := fun {p q} h7 hp hq hn =>
    ⟨fun h => hn ((q6 N _).2 ⟨h, by rw [card_pair h7, hr]⟩), fun z hz => by
         rcases mem_insert.1 hz with rfl | hz'
         · rw [erase_insert (by simp [h7])]; exact (h0.1 hq)
         · rw [mem_singleton.1 hz', pair_comm, erase_insert (by simp [h7.symm])]
           exact (h0.1 hp)⟩
  obtain ⟨C, hCs, hCc⟩ := pan N (hC e1 ha hb hab) (hC e2 hb hc hf)
    (fun h => by have := h ▸ mem_insert_self a {b}; simp [e1, e3] at this) (e := b) (by simp)
  exact hCc.1 ⟨{a, c}, h3, fun z hz => by
    have h1 := ne_of_mem_erase (hCs hz); have h2 := mem_of_mem_erase (hCs hz); simpa [h1] using h2⟩
 let o : α → Finset α := fun a => L.filter fun b => ({a, b} : Finset α) ∉ N.bases
 let C := L.image o
 have h5 : ∀ a ∈ L, ∀ b ∈ o a, o a = o b := fun a ha b hg => by
  obtain ⟨hb, hab⟩ := mem_filter.1 hg
  ext c; simp only [o, mem_filter]; exact and_congr_right fun hc =>
    ⟨h9 b hb a ha c hc (by rwa [pair_comm]), h9 a ha b hb c hc hab⟩
 have h6 : ∀ f : α → ℝ, ∑ P ∈ C, ∑ a ∈ P, f a = ∑ a ∈ L, f a := fun f => by
  rw [← sum_biUnion fun P1 h₁ P2 h₂ hh => by
    obtain ⟨a1, ha1, rfl⟩ := mem_image.1 h₁; obtain ⟨a2, ha2, rfl⟩ := mem_image.1 h₂
    exact disjoint_left.2 fun c c1 c2 => hh ((h5 a1 ha1 c c1).trans (h5 a2 ha2 c c2).symm)]
  refine sum_congr (Finset.ext fun a => ⟨fun h => by
    obtain ⟨_, hP, ha⟩ := mem_biUnion.1 h
    obtain ⟨_, _, rfl⟩ := mem_image.1 hP; exact (mem_filter.1 ha).1,
    fun ha => mem_biUnion.2 ⟨o a, mem_image_of_mem _ ha, mem_filter.2 ⟨ha, h8 a⟩⟩⟩) fun _ _ => rfl
 have hq : ∀ u v : α → ℝ, dotProduct u ((kk N [] x).mulVec v) =
    (∑ P ∈ C, ∑ a ∈ P, u a) * (∑ P ∈ C, ∑ b ∈ P, v b) -
    ∑ P ∈ C, (∑ a ∈ P, u a) * (∑ b ∈ P, v b) := fun u v => by
  have hl : dotProduct u ((kk N [] x).mulVec v) =
      ∑ a ∈ L, ∑ b ∈ L, if ({a, b} : Finset α) ∈ N.bases then u a * v b else 0 := by
    simp only [dotProduct, mulVec, hH, mul_sum, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
    rw [← sum_subset (subset_univ L) fun a _ ha => sum_eq_zero fun b _ =>
      if_neg fun h => ha (h0.2 ⟨_, h, by simp⟩)]
    exact sum_congr rfl fun a _ => (sum_subset (subset_univ L) fun b _ hb =>
      if_neg fun h => hb (h0.2 ⟨_, h, by simp⟩)).symm
  have hd : ∑ P ∈ C, (∑ a ∈ P, u a) * (∑ b ∈ P, v b) =
      ∑ a ∈ L, ∑ b ∈ L, if ({a, b} : Finset α) ∉ N.bases then u a * v b else 0 := by
    calc
      _ = ∑ P ∈ C, ∑ a ∈ P, ∑ b ∈ o a, u a * v b := sum_congr rfl fun P hP => by
        obtain ⟨c, hc, rfl⟩ := mem_image.1 hP; rw [sum_mul]
        exact sum_congr rfl fun a ha => by rw [← h5 c hc a ha, mul_sum]
      _ = _ := (h6 _).trans (sum_congr rfl fun a _ => by simp [o, sum_filter])
  rw [hl, h6 u, h6 v, hd, sum_mul]; simp_rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    by_cases h : ({a, b} : Finset α) ∈ N.bases <;> simp [h]
 intro u w hw; simp only [hq, ← sq] at hw ⊢
 exact pau C _ _ (fun P => ∑ a ∈ P, u a) (fun P => ∑ a ∈ P, w a) (by linarith)
private theorem c6 {β : Type*} [Fintype β]
  (A : Matrix β β ℝ) (hA : A.IsSymm) (v0 : β → ℝ) (h3 : ∀ b, 0 < v0 b)
  (h6 : A.mulVec v0 = v0)
  (hj : ∀ v, dotProduct v (A.mulVec v) ≤ dotProduct (A.mulVec v) (A.mulVec v))
  (h5 : ∀ a b, 0 ≤ A a b)
  (h7 : ∀ a b, ReflTransGen (fun p q => 0 < A p q) a b) : cx A := by
 classical
 have hH : A.IsHermitian := Matrix.ext fun a b => by simpa using congrArg (fun M => M a b) hA
 let eb := hH.eigenvectorBasis; let ev := hH.eigenvalues
 have h9 : ∀ (v : β → ℝ) a b, 0 ≤ A a b * v0 a * v0 b * (v a / v0 a - v b / v0 b) ^ 2 :=
  fun _ a b => mul_nonneg (mul_nonneg (mul_nonneg (h5 a b) (h3 a).le) (h3 b).le) (sq_nonneg _)
 have ha : ∀ v : β → ℝ, 2 * (dotProduct v v - dotProduct v (A.mulVec v)) =
    ∑ a, ∑ b, A a b * v0 a * v0 b * (v a / v0 a - v b / v0 b) ^ 2 := fun v => by
  have ht : ∀ a b, A a b * v0 a * v0 b * (v a / v0 a - v b / v0 b) ^ 2 =
     A a b * v0 b * (v a ^ 2 / v0 a) + A a b * v0 a * (v b ^ 2 / v0 b) -
     2 * (v a * (A a b * v b)) := fun a b => by
    have := (h3 a).ne'; have := (h3 b).ne'; field_simp; ring
  have hf : ∀ g : β → β → ℝ, (∀ a, ∑ b, g a b * v0 b = v0 a) →
     ∑ a, ∑ b, g a b * v0 b * (v a ^ 2 / v0 a) = dotProduct v v := fun g hg =>
    sum_congr rfl fun a _ => by rw [← sum_mul, hg a, mul_div_cancel₀ _ (h3 a).ne', sq]
  simp_rw [ht, sum_sub_distrib, sum_add_distrib]
  rw [hf A (congrFun h6), sum_comm (f := fun a b => A a b * v0 a * _),
    hf (fun b a => A a b) fun b => by
     simp_rw [show ∀ a, A a b = A b a from fun a => congrArg (fun M => M b a) hA]
     exact congrFun h6 b]
  simp only [dotProduct, mulVec, ← mul_sum]; ring
 have o : ∀ k, dotProduct (eb k).ofLp (eb k).ofLp = 1 := fun k => by
  have h := orthonormal_iff_ite.1 eb.orthonormal k k
  rw [if_pos rfl, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h; exact h
 have l : ∀ k, ev k ≤ 0 ∨ ev k = 1 ∧ ∃ c, ∀ b, (eb k).ofLp b = c * v0 b := fun k => by
  by_cases hk : ev k ≤ 0; · exact inl hk
  let ek := (eb k).ofLp; have hh : A.mulVec ek = ev k • ek := hH.mulVec_eigenvectorBasis k
  have h1 := hj ek; have h2 := ha ek
  rw [hh, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, o k] at h1
  rw [hh, dotProduct_smul, smul_eq_mul, o k] at h2
  have h0 : 0 ≤ ∑ a : β, ∑ b : β, A a b * v0 a * v0 b * (ek a / v0 a - ek b / v0 b) ^ 2 :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => h9 ek a b
  have hl : ev k = 1 := by nlinarith
  refine inr ⟨hl, ek k / v0 k, fun b => ?_⟩
  have hz : ∑ p, ∑ q, A p q * v0 p * v0 q * (ek p / v0 p - ek q / v0 q) ^ 2 = 0 := by linarith
  have hr : ek k / v0 k = ek b / v0 b := by
    induction h7 k b with
    | refl => rfl
    | @tail p0 q0 _ hpq ih =>
     have hm := (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
      sum_nonneg fun q _ => h9 ek p q).1 hz p0 (mem_univ p0)
     have hv := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => h9 ek p0 q).1 hm q0 (mem_univ q0)
     have hpos := mul_pos (mul_pos hpq (h3 p0)) (h3 q0)
     have hsq : (ek p0 / v0 p0 - ek q0 / v0 q0) ^ 2 = 0 := by nlinarith
     exact ih.trans (sub_eq_zero.1 (eq_zero_of_pow_eq_zero hsq))
  rw [hr, div_mul_cancel₀ _ (h3 b).ne']
 have h8 : ∀ k1 k2, 0 < ev k1 → 0 < ev k2 → k1 = k2 := fun k1 k2 h1 h2 => by
  by_contra hn; obtain ⟨_, c1, hc1⟩ := (l k1).resolve_left h1.not_ge
  obtain ⟨_, c2, hc2⟩ := (l k2).resolve_left h2.not_ge
  have ho : ∑ b, (eb k1).ofLp b * (eb k2).ofLp b = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using eb.orthonormal.2 hn
  simp_rw [hc1, hc2, show ∀ b, c1 * v0 b * (c2 * v0 b) = c1 * c2 * v0 b ^ 2 by intro; ring,
    ← mul_sum] at ho
  have hp : 0 < ∑ b, v0 b ^ 2 := sum_pos (fun b _ => sq_pos_of_pos (h3 b)) ⟨k1, mem_univ k1⟩
  rcases mul_eq_zero.1 ((mul_eq_zero.1 ho).resolve_right hp.ne') with rfl | rfl
  · have := o k1; simp [dotProduct, hc1] at this
  · have := o k2; simp [dotProduct, hc2] at this
 let t : (β → ℝ) → β → ℝ := fun u k =>
  @inner ℝ (EuclideanSpace ℝ β) _ (eb k) ((WithLp.equiv 2 (β → ℝ)).symm u)
 have hi : ∀ u w, dotProduct u (A.mulVec w) = ∑ k, ev k * t u k * t w k := fun u w => by
  have hw' : w = ∑ k, t w k • (eb k).ofLp := by
    simpa [t] using congrArg WithLp.ofLp (eb.sum_repr' ((WithLp.equiv 2 (β → ℝ)).symm w)).symm
  conv_lhs => rw [hw']
  rw [Matrix.mulVec_sum, dotProduct_sum]; refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis k, smul_smul, dotProduct_smul, smul_eq_mul]
  have : dotProduct u (eb k).ofLp = t u k := by
    simp [t, EuclideanSpace.inner_eq_star_dotProduct]
  rw [this]; ring
 intro u w hw; obtain ⟨k0, hk0⟩ : ∃ k0, 0 < ev k0 := of_not_not fun hu => hw.not_ge (by
  rw [hi w w]; exact Finset.sum_nonpos fun k _ => by
    have : ev k ≤ 0 := not_lt.1 fun h => hu ⟨k, h⟩
    nlinarith [sq_nonneg (t w k)])
 have hq := ((l k0).resolve_left hk0.not_ge).1; let R := univ.erase k0
 have hR : ∀ k ∈ R, 0 ≤ -ev k := fun k hk => neg_nonneg.2
  (not_lt.1 fun h => ne_of_mem_erase hk (h8 k k0 h hk0))
 have hb : ∀ p q, dotProduct p (A.mulVec q) = t p k0 * t q k0 -
    ∑ k ∈ R, (sqrt (-ev k) * t p k) * (sqrt (-ev k) * t q k) := fun p q => by
  rw [hi p q, ← add_sum_erase _ _ (mem_univ k0), hq, one_mul, sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg (t p k0 * t q k0 + ·) (sum_congr rfl fun k hk => ?_)
  have hsq : sqrt (-ev k) * sqrt (-ev k) = -ev k := Real.mul_self_sqrt (hR k hk)
  linear_combination t p k * t q k * hsq
 simp only [hb, ← sq] at hw ⊢; exact pau R (t u k0) (t w k0) (fun k => sqrt (-ev k) * t u k)
  (fun k => sqrt (-ev k) * t w k) (by linarith)
private theorem pa9.{u} :
  ∀ d, 2 ≤ d → ∀ {α : Type u} [DecidableEq α] [Fintype α] (N : FinMatroid α), N.rank = d →
    ∀ vs : List (α → ℝ), vs.length + 2 ≤ d → (∀ v ∈ vs, ∀ a, 0 < v a) →
     ∀ x : α → ℝ, (∀ a, 0 < x a) → cx (kk N vs x) := by
 intro d; induction d using Nat.strong_induction_on with
 | h d ih =>
  intro hd α _ _ N h9 vs hf ub x hx; by_cases uk : d = 2
  · subst uk; rw [List.eq_nil_of_length_eq_zero (show vs.length = 0 by omega)]
    exact pa5 N h9 x
  have h5 : ∀ ws : List (α → ℝ), ws.length + 3 ≤ d → (∀ v ∈ ws, ∀ a, 0 < v a) →
     ∀ y : α → ℝ, (∀ a, 0 < y a) → cx (kk N ws y) := by
    intro ws uu u3 y hy; let Q := kk N ws y; let m : ℝ := ((d - 2 - ws.length : ℕ) : ℝ)
    have hm : 0 < m := Nat.cast_pos.2 (by omega)
    let T : α → α → α → ℝ := fun i j k => if i = j ∨ i = k ∨ j = k then 0 else
     ∑ B ∈ N.bases.filter fun B => i ∈ B ∧ j ∈ B ∧ k ∈ B, qu ws y (((B.erase i).erase j).erase k)
    have ho : ∀ a b, 0 ≤ Q a b := fun a b => by
     simp only [Q, kk]; split_ifs; · exact le_rfl
     exact sum_nonneg fun _ _ => g1 ws y _ (fun v hv z => (u3 v hv z).le) fun z => (hy z).le
    have h6 : ∀ {a b}, a ≠ b → (∃ B ∈ N.bases, a ∈ B ∧ b ∈ B) → 0 < Q a b :=
     fun {a b} hn ⟨B, hB, ha, hb⟩ => by
       simp only [Q, kk, hn, ↓reduceIte]; exact sum_pos' (fun _ _ => g1 ws y _
        (fun v hv z => (u3 v hv z).le) fun z => (hy z).le)
        ⟨B, mem_filter.2 ⟨hB, ha, hb⟩, cg ws y _ (by
          rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hn, hb⟩),
           card_erase_of_mem ha, q4 N hB, h9]; omega) u3 hy⟩
    classical
    let L : Finset α := univ.filter fun a => N.IsIndep {a}
    have hh : ∀ {a}, a ∈ L ↔ N.IsIndep {a} := fun {a} => mem_filter.trans (and_iff_right (mem_univ
      a))
    have uc : ∀ a ∉ L, ∀ b, Q a b = 0 := fun a ha b => by
     simp only [Q, kk]; split_ifs; · rfl
     exact sum_eq_zero fun B hB => (ha (hh.2 ⟨B, (mem_filter.1 hB).1,
       singleton_subset_iff.2 (mem_filter.1 hB).2.1⟩)).elim
    have t : ∀ i ∈ L, 0 < Q.mulVec y i := fun i hi => by
     obtain ⟨B, hB, hiB⟩ := hh.1 hi; have ud := hiB (mem_singleton_self i)
     obtain ⟨j, hj⟩ := card_pos.1 (show 0 < (B.erase i).card by
       rw [card_erase_of_mem ud, q4 N hB, h9]; omega)
     exact sum_pos' (fun k _ => mul_nonneg (ho i k) (hy k).le) ⟨j, mem_univ j,
       mul_pos (h6 (ne_of_mem_erase hj).symm ⟨B, hB, ud, mem_of_mem_erase hj⟩) (hy j)⟩
    have ht : ∀ a b, ∑ c, y c * T a b c = m * Q a b := fun a b => by
     by_cases hn : a = b; · subst hn; simp [T, Q, kk]
     simp only [T, Q, kk, hn, false_or, ↓reduceIte]
     have h2 : ∀ c, y c * (if a = c ∨ b = c then 0 else
        ∑ B ∈ N.bases.filter fun B => a ∈ B ∧ b ∈ B ∧ c ∈ B,
          qu ws y (((B.erase a).erase b).erase c)) =
        ∑ B ∈ N.bases.filter fun B => a ∈ B ∧ b ∈ B, if c ∈ (B.erase a).erase b then
           y c * qu ws y (((B.erase a).erase b).erase c) else 0 := fun c => by
       by_cases u4 : a = c; · subst u4; simp
       by_cases u5 : b = c; · subst u5; simp
       simp only [u4, u5, or_self, ↓reduceIte, mul_sum, ← sum_filter, filter_filter]
       exact sum_congr (by ext B; simp [Ne.symm u4, Ne.symm u5, and_assoc]) fun _ _ => rfl
     simp_rw [h2]; rw [sum_comm, mul_sum]
     refine sum_congr rfl fun B hB => ?_
     obtain ⟨hBm, ha, hb⟩ := mem_filter.1 hB; have ul : ((B.erase a).erase b).card = d - 2 := by
       rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hn, hb⟩),
        card_erase_of_mem ha, q4 N hBm, h9]; omega
     rw [← sum_filter, filter_univ_mem, fd ws y _ (by omega), ul]
    have u0 : ∀ i j k, T i j k = T j k i := fun i j k => by
     by_cases h : i = j ∨ i = k ∨ j = k
     · dsimp only [T]; rw [if_pos h, if_pos (by rcases h with rfl | rfl | rfl <;> simp)]
     · simp only [T, h, show ¬ (j = k ∨ j = i ∨ k = i) by tauto, ↓reduceIte]
       refine sum_congr (by ext B; simp [and_comm, and_left_comm]) fun B _ => ?_
       exact congrArg (qu ws y) (by ext z; simp only [mem_erase]; tauto)
    have um : ∀ i ∈ L, ∀ u : α → ℝ,
       ∑ j, ∑ k, u j * u k * T i j k ≤ m * (Q.mulVec u i) ^ 2 / Q.mulVec y i := fun i ua u => by
     have hi := hh.1 ua; let Ni := N.contract {i}
     have ue : ∀ B', B' ∈ Ni.bases ↔ insert i (B'.image Subtype.val) ∈ N.bases := fun B' => by
       rw [z7 N Subset.rfl hi ((q3 N _).1 hi).symm]; simp [union_comm]
     have un : ∀ (ls : List (α → ℝ)) (S : Finset {z : α // z ∉ ({i} : Finset α)}),
        qu (ls.map fun v z => v z.1) (fun z => y z.1) S =
          qu ls y (S.image Subtype.val) := fun ls => by
       induction ls with
       | nil => intro S; exact (Finset.prod_image fun _ _ _ _ => Subtype.ext).symm
       | cons v ls ihl =>
        intro S; simp only [List.map_cons, qu, sum_image fun _ _ _ _ => Subtype.ext]
        exact sum_congr rfl fun z _ => congrArg (_ * ·)
          ((ihl _).trans (by rw [image_erase Subtype.val_injective]))
     let ws' := ws.map fun v (z : {z : α // z ∉ ({i} : Finset α)}) => v z.1
     have uo : ∀ j k : {z : α // z ∉ ({i} : Finset α)},
        kk Ni ws' (fun z => y z.1) j k = T i j.1 k.1 := fun j k => by
       have up : i ≠ j.1 := Ne.symm (notMem_singleton.1 j.2)
       have uq : i ≠ k.1 := Ne.symm (notMem_singleton.1 k.2)
       simp only [kk, T, up, uq, false_or, Subtype.ext_iff]; split_ifs with hjk; · rfl
       refine sum_bij (fun B' _ => insert i (B'.image Subtype.val)) (fun B' h => by
             obtain ⟨b, hj, hk⟩ := mem_filter.1 h
             exact mem_filter.2 ⟨(ue B').mp b, mem_insert_self i _,
              mem_insert_of_mem (mem_image_of_mem _ hj),
              mem_insert_of_mem (mem_image_of_mem _ hk)⟩)
        (fun B1 _ B2 _ he => Finset.ext fun w => by
          simpa [notMem_singleton.1 w.2] using Finset.ext_iff.1 he w.1)
        (fun B h => by
          obtain ⟨b, hiB, hjB, hkB⟩ := mem_filter.1 h
          let B' : Finset {z : α // z ∉ ({i} : Finset α)} := univ.filter (·.1 ∈ B)
          have hs : insert i (B'.image Subtype.val) = B := by
           ext z; by_cases zi : z = i <;> simp [B', zi, hiB]
          exact ⟨B', mem_filter.2 ⟨(ue B').mpr (hs ▸ b), by simp [B', hjB],
           by simp [B', hkB]⟩, hs⟩)
        fun B' _ => (un ws _).trans (by
          rw [erase_insert fun h => by
            obtain ⟨w, _, hw⟩ := mem_image.1 h; exact w.2 (by simp [hw]),
           image_erase Subtype.val_injective, image_erase Subtype.val_injective])
     have h0 : ∀ p q : α → ℝ, dotProduct (fun z : {z : α // z ∉ ({i} : Finset α)} => p z.1)
          ((kk Ni ws' fun z => y z.1).mulVec fun z => q z.1) =
        ∑ j, ∑ k, p j * q k * T i j k := fun p q => by
       have hsub : ∀ g : α → ℝ, g i = 0 →
          ∑ z : {z : α // z ∉ ({i} : Finset α)}, g z.1 = ∑ a, g a := fun g hg => by
        rw [← add_sum_erase _ g (mem_univ i), hg, zero_add]
        exact sum_bij (fun (z : {z : α // z ∉ ({i} : Finset α)}) _ => z.1)
          (fun z _ => mem_erase.2 ⟨notMem_singleton.1 z.2, mem_univ _⟩)
          (fun _ _ _ _ => Subtype.ext)
          (fun a ha => ⟨⟨a, notMem_singleton.2 (ne_of_mem_erase ha)⟩,
           mem_univ _, rfl⟩) fun _ _ => rfl
       simp only [dotProduct, mulVec, uo, mul_sum]
       refine (sum_congr rfl fun j _ => (sum_congr rfl fun k _ =>
        show p j.1 * (T i j.1 k.1 * q k.1) = p j.1 * (q k.1 * T i j.1 k.1) by ring).trans
        (hsub (fun k => p j.1 * (q k * T i j.1 k))
          (by dsimp [T]; rw [if_pos (inr (inl rfl)), mul_zero, mul_zero]))).trans
        ((hsub (fun j => ∑ k, p j * (q k * T i j k)) (sum_eq_zero fun k _ => by
           dsimp [T]; rw [if_pos (inl rfl), mul_zero, mul_zero])).trans
          (sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring))
     have u6 : ∀ p : α → ℝ, ∑ j, ∑ k, p j * y k * T i j k = m * Q.mulVec p i := fun p => by
       simp_rw [show ∀ j k, p j * y k * T i j k = p j * (y k * T i j k) by intros; ring,
        ← mul_sum, ht, mulVec, dotProduct, mul_sum]
       exact sum_congr rfl fun _ _ => by ring
     have hlor := ih (d - 1) (by omega) (by omega) Ni
       (by rw [g6, h9, (q3 N _).1 hi, card_singleton])
       ws' (by simp [ws']; omega)
       (fun _ hv z => by obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv; exact u3 v hv' z.1)
       (fun z => y z.1) (fun z => hy z.1) (fun z => u z.1) (fun z => y z.1)
       (by rw [h0, u6]; exact mul_pos hm (t i ua))
     rw [h0, h0, h0, u6, u6] at hlor; rw [le_div_iff₀ (t i ua)]; nlinarith
    have u1 : ∀ u, dotProduct u (Q.mulVec u) ≤
       ∑ i ∈ L, y i * (Q.mulVec u i) ^ 2 / Q.mulVec y i := fun u => by
     refine le_of_mul_le_mul_left ?_ hm
     have hs := sum_le_sum (s := L) fun i hi => mul_le_mul_of_nonneg_left (um i hi u) (hy i).le
     have hl : ∑ i ∈ L, y i * ∑ j, ∑ k, u j * u k * T i j k = m * dotProduct u (Q.mulVec u) := by
       have hsub : ∑ i ∈ L, y i * ∑ j, ∑ k, u j * u k * T i j k =
          ∑ i, y i * ∑ j, ∑ k, u j * u k * T i j k :=
        sum_subset (subset_univ L) fun i _ hi => mul_eq_zero_of_right _
          (sum_eq_zero fun j _ => sum_eq_zero fun k _ => mul_eq_zero_of_right _ (by
           dsimp only [T]; split_ifs; · rfl
           exact sum_eq_zero fun B hB => (hi (hh.2 ⟨B, (mem_filter.1 hB).1,
            singleton_subset_iff.2 (mem_filter.1 hB).2.1⟩)).elim))
       rw [hsub]
       simp_rw [mul_sum]; rw [sum_comm]
       calc
        _ = ∑ j, ∑ k, u j * u k * ∑ i, y i * T j k i := sum_congr rfl fun j _ => by
           rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
           rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [u0]; ring
        _ = _ := by
           simp_rw [ht]; simp only [dotProduct, mulVec, mul_sum]
           exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
     rwa [hl, show ∑ i ∈ L, y i * (m * (Q.mulVec u i) ^ 2 / Q.mulVec y i) =
       m * ∑ i ∈ L, y i * (Q.mulVec u i) ^ 2 / Q.mulVec y i by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring] at hs
    have h7 : ∀ p q, Q p q = Q q p := fun p q =>
     congrArg (fun M => M q p) (pa7 N ws y)
    let sc : L → ℝ := fun a => sqrt (y a.1 / Q.mulVec y a.1)
    have l : ∀ a, 0 < sc a := fun a => Real.sqrt_pos.2 (div_pos (hy a.1) (t a.1 a.2))
    let A : Matrix L L ℝ := fun a b => sc a * Q a.1 b.1 * sc b
    have uf : A.IsSymm := Matrix.ext fun a b => by change sc b * _ * _ = _; rw [h7]; ring
    let v0 : L → ℝ := fun a => sqrt (y a.1 * Q.mulVec y a.1)
    have h8 : ∀ a (f : α → ℝ), ∑ b : L, Q a b.1 * f b.1 = ∑ b, Q a b * f b := fun a f => by
     rw [← sum_subset (subset_univ L) fun b _ hb => by
       rw [h7, uc b hb, zero_mul]]
     exact sum_attach L fun b => Q a b * f b
    have u7 : A.mulVec v0 = v0 := funext fun a => by
     have u8 := t a.1 a.2
     have h1 : ∀ b : L, sc a * Q a.1 b.1 * sc b * v0 b = sc a * (Q a.1 b.1 * y b.1) := fun b => by
       have hb := (t b.1 b.2).ne'; have : sc b * v0 b = y b.1 := by
        rw [← Real.sqrt_mul (div_pos (hy b.1) (t b.1 b.2)).le,
          show y b.1 / Q.mulVec y b.1 * (y b.1 * Q.mulVec y b.1) = y b.1 ^ 2 by field_simp,
          Real.sqrt_sq (hy b.1).le]
       rw [mul_assoc (sc a * _), this]; ring
     simp only [mulVec, dotProduct, A, h1, ← mul_sum, h8]; change sc a * Q.mulVec y a.1 = v0 a
     rw [← Real.sqrt_sq u8.le, ← Real.sqrt_mul (div_pos (hy a.1) u8).le]
     dsimp only [v0]; congr 1; have := u8.ne'; field_simp
    have ur : ∀ v : L → ℝ, dotProduct v (A.mulVec v) ≤ dotProduct (A.mulVec v) (A.mulVec v) :=
     fun v => by
       let u : α → ℝ := fun z => if hz : z ∈ L then sc ⟨z, hz⟩ * v ⟨z, hz⟩ else 0
       have ug : ∀ a : L, A.mulVec v a = sc a * Q.mulVec u a.1 := fun a => by
        simp only [mulVec, dotProduct, A, ← h8 a u, mul_sum]
        exact sum_congr rfl fun b _ => by simp only [u, dif_pos b.2]; ring
       have hl : dotProduct v (A.mulVec v) = dotProduct u (Q.mulVec u) := by
        simp only [dotProduct, ug]; rw [← sum_subset (subset_univ L) fun z _ hz => by simp [u, hz],
          ← sum_attach L fun z => u z * Q.mulVec u z]
        exact sum_congr rfl fun a _ => by simp only [u, dif_pos a.2]; ring
       have hr : dotProduct (A.mulVec v) (A.mulVec v) =
          ∑ i ∈ L, y i * (Q.mulVec u i) ^ 2 / Q.mulVec y i := by
        simp only [dotProduct, ug, ← sum_attach L]; refine sum_congr rfl fun a _ => ?_
        have : sc a ^ 2 = y a.1 / Q.mulVec y a.1 := sq_sqrt (div_pos (hy a.1) (t a.1 a.2)).le
        linear_combination (Q.mulVec u a.1) ^ 2 * this
       rw [hl, hr]; exact u1 u
    have u2 : ∀ a b : L, ReflTransGen (fun p q => 0 < A p q) a b := by
     have uh : ∀ {p q : L}, p ≠ q → (∃ B ∈ N.bases, p.1 ∈ B ∧ q.1 ∈ B) → 0 < A p q :=
       fun us hB => mul_pos (mul_pos (l _) (h6 (Subtype.ext_iff.not.1 us) hB)) (l _)
     obtain ⟨B0, hB0⟩ := N.nonempty; have ui : ∀ p : L, ∃ b : L, b.1 ∈ B0 ∧
        ReflTransGen (fun r s => 0 < A r s) p b := fun p => by
       by_cases hp : p.1 ∈ B0; · exact ⟨p, hp, .refl⟩
       obtain ⟨C, hCc, hpC, hCs, hCi⟩ := jg N hB0 hp
       obtain ⟨z, hzC, hzp⟩ : ∃ z ∈ C, z ≠ p.1 := of_not_not fun ut =>
        hCc.1 (zm N (hh.1 p.2) fun w hw => mem_singleton.2 (of_not_not fun h => ut ⟨w, hw, h⟩))
       have uj := (mem_insert.1 (hCs hzC)).resolve_left hzp
       obtain ⟨q, hq⟩ := card_pos.1 (show 0 < (B0.erase z).card by
        rw [card_erase_of_mem uj, q4 N hB0, h9]; omega)
       have u9 := mem_of_mem_erase hq; refine ⟨⟨q, hh.2 ⟨B0, hB0,
        singleton_subset_iff.2 u9⟩⟩, u9, .single (uh
        (fun h => hp (congrArg Subtype.val h ▸ u9))
        ⟨_, (hCi z uj).1 hzC, mem_insert_self _ _, mem_insert_of_mem hq⟩)⟩
     intro a b; obtain ⟨a', haB, ha⟩ := ui a; obtain ⟨b', hbB, hb⟩ := ui b
     have hs : ∀ {p q}, ReflTransGen (fun r s => 0 < A r s) p q →
        ReflTransGen (fun r s => 0 < A r s) q p := fun h => by
       induction h with
       | refl => exact .refl
       | @tail b c _ hst ih' =>
         exact (ReflTransGen.single (by
          have he : A c b = A b c := congrArg (fun M => M b c) uf; rwa [he])).trans ih'
     exact (ha.trans (if he : a' = b' then he ▸ .refl
       else .single (uh he ⟨B0, hB0, haB, hbB⟩))).trans (hs hb)
    have hlor := c6 A uf v0 (fun a => Real.sqrt_pos.2 (mul_pos (hy a.1) (t a.1 a.2))) u7 ur
     (fun a b => mul_nonneg (mul_nonneg (l a).le (ho _ _)) (l b).le) u2
    have o : ∀ p q : α → ℝ, dotProduct p (Q.mulVec q) =
       dotProduct (fun a : L => p a.1 / sc a) (A.mulVec fun b => q b.1 / sc b) := fun p q => by
     simp only [dotProduct, mulVec, A]
     rw [← sum_subset (subset_univ L) fun z _ hz => by simp [uc z hz],
       ← sum_attach L fun z => p z * ∑ b, Q z b * q b]
     refine sum_congr rfl fun a _ => ?_
     rw [show ∑ b : L, sc a * Q a.1 b.1 * sc b * (q b.1 / sc b) =
       sc a * ∑ b : L, Q a.1 b.1 * q b.1 by
        rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
        have := (l b).ne'; field_simp, h8]
     have := (l a).ne'; field_simp
    intro u w hw; rw [o u u, o w w, o u w]; exact hlor _ _ (by rwa [← o w w])
  by_cases h3 : vs.length + 3 ≤ d; · exact h5 vs h3 ub x hx
  cases vs with
  | nil => simp only [List.length_nil] at hf h3; omega
  | cons v vs' =>
    rw [show kk N (v :: vs') x = kk N vs' v from Matrix.ext fun j k => by
     simp only [kk]; split_ifs with hjk; · rfl
     refine sum_congr rfl fun B hB => pah _ _ _ _ ?_
     obtain ⟨b, hj, hk⟩ := mem_filter.1 hB; rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hjk, hk⟩),
       card_erase_of_mem hj, q4 N b, h9]
     simp only [List.length_cons] at hf h3 ⊢; omega]
    exact h5 vs' (by simp only [List.length_cons] at hf h3; omega) (fun u hu => ub u
      (List.mem_cons_of_mem v hu)) v
     (ub v List.mem_cons_self)
private theorem kd {E : Type*} [DecidableEq E] (A B : Finset E) (e : E) (b : Bool) :
   (e, b) ∈ A.map ⟨fun z => (z, false), fun _ _ h => (mk.inj h).1⟩ ∪
     B.map ⟨fun z => (z, true), fun _ _ h => (mk.inj h).1⟩ ↔
   (if b then e ∈ B else e ∈ A) := by
 cases b <;> simp only [mem_union, mem_map, Bool.false_eq_true, ↓reduceIte]
 · refine ⟨?_, fun h => inl ⟨e, h, rfl⟩⟩
   rintro (⟨a, ha, h⟩ | ⟨_, _, h⟩)
   · exact (mk.inj h).1 ▸ ha
   · cases h
 · refine ⟨?_, fun h => inr ⟨e, h, rfl⟩⟩
   rintro (⟨_, _, h⟩ | ⟨a, ha, h⟩)
   · cases h
   · exact (mk.inj h).1 ▸ ha
private theorem g7 (M : FinMatroid E) :
  let dsBases : Finset (Finset (E × Bool)) := (M.bases ×ˢ M.bases).image (fun p =>
      p.1.map ⟨fun e => (e, false), fun _ _ h => (mk.inj h).1⟩ ∪
      p.2.map ⟨fun e => (e, true), fun _ _ h => (mk.inj h).1⟩)
  dsBases.Nonempty ∧ ∀ ⦃B1 B2 : Finset (E × Bool)⦄, B1 ∈ dsBases → B2 ∈ dsBases →
      ∀ ⦃x : E × Bool⦄, x ∈ B1 \ B2 → ∃ y ∈ B2 \ B1, insert y (B1.erase x) ∈ dsBases := by
 intro dsBases; let ef : E ↪ E × Bool := ⟨fun e => (e, false), fun _ _ h => (mk.inj h).1⟩
 let et : E ↪ E × Bool := ⟨fun e => (e, true), fun _ _ h => (mk.inj h).1⟩
 obtain ⟨B0, hB0⟩ := M.nonempty; refine ⟨⟨B0.map ef ∪ B0.map et, mem_image.2 ⟨(B0, B0),
  mem_product.2 ⟨hB0, hB0⟩, rfl⟩⟩, ?_⟩
 intro B1 B2 w q ⟨e, b⟩ hx; obtain ⟨⟨A1, C1⟩, hp1, rfl⟩ := mem_image.1 w
 obtain ⟨⟨A2, C2⟩, hp2, rfl⟩ := mem_image.1 q; obtain ⟨hA1, hC1⟩ := mem_product.1 hp1
 obtain ⟨hA2, hC2⟩ := mem_product.1 hp2; cases b with
 | false =>
  have he : e ∈ A1 \ A2 := by
    simp only [mem_sdiff, mem_union, mem_map] at hx
    refine mem_sdiff.2 ⟨?_, fun h => hx.2 (inl ⟨e, h, rfl⟩)⟩
    rcases hx.1 with ⟨a, ha, h⟩ | ⟨a, _, h⟩
    · exact (mk.inj h).1 ▸ ha
    · cases h
  obtain ⟨f, hf, hA'⟩ := M.exchange hA1 hA2 he
  refine ⟨(f, false), ?_, mem_image.2 ⟨(insert f (A1.erase e), C1), mem_product.2 ⟨hA', hC1⟩, ?_⟩⟩
  · simp only [mem_sdiff, mem_union, mem_map]
    exact ⟨inl ⟨f, (mem_sdiff.1 hf).1, rfl⟩, fun h => by
      rcases h with ⟨a, ha, heq⟩ | ⟨_, _, heq⟩
      · exact (mem_sdiff.1 hf).2 ((mk.inj heq).1 ▸ ha)
      · cases heq⟩
  · ext ⟨z, c⟩
    rw [mem_insert, mem_erase, kd, kd]; cases c <;> simp
 | true =>
  have he : e ∈ C1 \ C2 := by
    simp only [mem_sdiff, mem_union, mem_map] at hx
    refine mem_sdiff.2 ⟨?_, fun h => hx.2 (inr ⟨e, h, rfl⟩)⟩
    rcases hx.1 with ⟨a, _, h⟩ | ⟨a, ha, h⟩
    · cases h
    · exact (mk.inj h).1 ▸ ha
  obtain ⟨f, hf, hC'⟩ := M.exchange hC1 hC2 he
  refine ⟨(f, true), ?_, mem_image.2 ⟨(A1, insert f (C1.erase e)), mem_product.2 ⟨hA1, hC'⟩, ?_⟩⟩
  · simp only [mem_sdiff, mem_union, mem_map]
    exact ⟨inr ⟨f, (mem_sdiff.1 hf).1, rfl⟩, fun h => by
      rcases h with ⟨_, _, heq⟩ | ⟨a, ha, heq⟩
      · cases heq
      · exact (mem_sdiff.1 hf).2 ((mk.inj heq).1 ▸ ha)⟩
  · ext ⟨z, c⟩
    rw [mem_insert, mem_erase, kd, kd]; cases c <;> simp
private theorem f8 {α : Type*} [DecidableEq α] : ∀ (m : ℕ) (f : Fin m → ℝ → α → ℝ) (S : Finset α),
   (∀ i a, Continuous (fun t => f i t a)) →
   Continuous (fun t => qu (List.ofFn (fun i => f i t)) (fun _ => 1) S)
 | 0, _, _, _ => by simp only [List.ofFn_zero]; exact continuous_const
 | m + 1, f, S, hcont => by
  have heq : ∀ t, qu (List.ofFn (fun i : Fin (m + 1) => f i t)) (fun _ => 1) S = ∑ a ∈ S, f 0 t a *
     qu (List.ofFn (fun i : Fin m => f i.succ t)) (fun _ => 1) (S.erase a) := by
   intro t; rw [List.ofFn_succ]; rfl
  simp_rw [heq]
  exact continuous_finsetSum S (fun a _ => (hcont 0 a).mul (f8 m (fun i => f i.succ) (S.erase a)
    (fun i b => hcont i.succ b)))
private theorem fj {E : Type*} [DecidableEq E] :
  ∀ l : List E, l.Nodup → ∀ S : Finset (E × Bool), S.card = l.length →
    qu (l.map fun e (p : E × Bool) => if p.1 = e then (1 : ℝ) else 0) (fun _ => 1) S =
    if ∀ e ∈ l, ((e, false) ∈ S) ≠ ((e, true) ∈ S) then 1 else 0
 | [], _, S, hSc => by rw [card_eq_zero.1 hSc]; simp [qu]
 | e :: rest, hnd, S, hSc => by
  obtain ⟨hen, hnd'⟩ := List.nodup_cons.1 hnd
  simp only [List.map_cons, qu, List.length_cons] at hSc ⊢; have hre : ∀ p : E × Bool, p.1 = e →
      ((∀ a ∈ rest, ((a, false) ∈ S.erase p) ≠ ((a, true) ∈ S.erase p)) ↔
       (∀ a ∈ rest, ((a, false) ∈ S) ≠ ((a, true) ∈ S))) := fun p hp =>
    forall_congr' fun a => imp_congr_right fun ha => by
      have hne : ∀ b, (a, b) ≠ p := fun _ h => hen (hp ▸ congrArg Prod.fst h ▸ ha)
      simp [hne]
  rw [sum_congr rfl fun p hp => show _ = if p.1 = e then
      (if ∀ a ∈ rest, ((a, false) ∈ S) ≠ ((a, true) ∈ S) then (1 : ℝ) else 0) else 0 by
    by_cases hpe : p.1 = e
    · rw [if_pos hpe, one_mul, if_pos hpe, fj rest hnd' _
        (by rw [card_erase_of_mem hp, hSc]; rfl), if_congr (hre p hpe) rfl rfl]
    · simp [hpe]]
  have hone : ∀ b : Bool, (e, b) ∈ S → (e, !b) ∉ S →
      (∑ x ∈ S, if x.1 = e then if ∀ a ∈ rest, ((a, false) ∈ S) ≠ ((a, true) ∈ S)
        then (1 : ℝ) else 0 else 0) =
      if ∀ a ∈ e :: rest, ((a, false) ∈ S) ≠ ((a, true) ∈ S) then 1 else 0 :=
    fun b hb hnb => by
      rw [← add_sum_erase _ _ hb, if_pos rfl, sum_eq_zero fun p hp => if_neg
        fun h => ne_of_mem_erase hp (by
         rcases p with ⟨a, c⟩; subst h
         cases b <;> cases c <;> first | rfl | exact (hnb (mem_of_mem_erase hp)).elim),
        add_zero]
      have heb : ((e, false) ∈ S) ≠ ((e, true) ∈ S) := by
        cases b <;> intro h <;> [exact hnb (h.mp hb); exact hnb (h.mpr hb)]
      exact if_congr ⟨fun h => List.forall_mem_cons.2 ⟨heb, h⟩,
        fun h => (List.forall_mem_cons.1 h).2⟩ rfl rfl
  by_cases hf : (e, false) ∈ S <;> by_cases ht : (e, true) ∈ S
  · rw [sum_eq_zero fun p _ => by
      split_ifs with _ hall; swap; · rfl
      swap; · rfl
      exfalso
      let g : E → E × Bool := fun a => if (a, false) ∈ S then (a, false) else (a, true)
      have hc := card_le_card (s := rest.toFinset.image g)
        (t := (S.erase (e, false)).erase (e, true)) (Finset.image_subset_iff.2 fun a ha => by
         have w := List.mem_toFinset.1 ha; have hne : a ≠ e := fun h => hen (h ▸ w)
         have q : g a ∈ S := by
          have := hall a w; dsimp only [g]; split_ifs with h1; exacts [h1, by tauto]
         exact mem_erase.2 ⟨by dsimp [g]; split_ifs <;> simp [hne],
          mem_erase.2 ⟨by dsimp [g]; split_ifs <;> simp [hne], q⟩⟩)
      rw [card_image_of_injective _ fun a b h => by dsimp [g] at h; split_ifs at h <;> exact (mk.inj
                                                     h).1,
        List.toFinset_card_of_nodup hnd', card_erase_of_mem (by simp [ht]),
        card_erase_of_mem hf, hSc] at hc
      have := (card_pair (by simp : (e, false) ≠ (e, true))) ▸ card_le_card
        (insert_subset_iff.2 ⟨hf, singleton_subset_iff.2 ht⟩); omega,
      if_neg fun h => h e List.mem_cons_self (by simp [hf, ht])]
  · exact hone false hf ht
  · exact hone true ht hf
  · rw [sum_eq_zero fun ⟨a, b⟩ hp => if_neg fun h => by subst h; cases b <;> contradiction,
      if_neg fun h => h e List.mem_cons_self (by simp [hf, ht])]
private theorem pao (M : FinMatroid E) (hr : 2 ≤ M.rank) {u v : E} (h3 : u ≠ v)
  {rem : Finset E} (h5 : rem.card = 2 * M.rank - 2)
  (h6 : (univ.erase u).erase v = rem) :
  ((M.bases ×ˢ M.bases).filter fun bc => u ∈ bc.1 ∧ u ∈ bc.2 ∧
   ∀ e ∈ rem, (e ∈ bc.1) ≠ (e ∈ bc.2)).card = 2 * M.cdMinorCount u v := by
 subst h6; let rem := (univ.erase u).erase v; change rem.card = 2 * M.rank - 2 at h5
 have w : u ∉ rem := by simp [rem, h3]
 let S := rem.powerset.filter fun A => insert u A ∈ M.bases ∧ insert u (rem \ A) ∈ M.bases
 refine (card_bij (fun bc _ => bc.1.erase u) (fun ⟨b1, b2⟩ h => by
   obtain ⟨hm, u1, u2, q⟩ := mem_filter.1 h; obtain ⟨hb1, hb2⟩ := mem_product.1 hm
   have h1 : (b1 ∩ rem).card + (b2 ∩ rem).card = rem.card := by
    rw [← card_union_of_disjoint (disjoint_left.2 fun e a b =>
      q e (mem_inter.1 a).2 (eq_true (mem_inter.1 a).1 ▸ eq_true (mem_inter.1 b).1 ▸ rfl))]
    refine congrArg Finset.card (Finset.ext fun e => ⟨fun he =>
      (mem_union.1 he).elim (fun x => (mem_inter.1 x).2) fun x => (mem_inter.1 x).2, fun t => by
      have hh := q e t; by_cases h' : e ∈ b1
      · exact mem_union_left _ (mem_inter.2 ⟨h', t⟩)
      · exact mem_union_right _ (mem_inter.2 ⟨of_not_not fun h2 => hh (by simp [h', h2]), t⟩)⟩)
   have o : ∀ b ∈ M.bases, u ∈ b → (b ∩ rem).card + 1 ≤ M.rank := fun b hb ub => by
    rw [← q4 M hb, ← card_insert_of_notMem fun h => w (mem_inter.1 h).2]
    exact card_le_card (insert_subset_iff.2 ⟨ub, inter_subset_left⟩)
   have l1 := o b1 hb1 u1; have l2 := o b2 hb2 u2
   have l : ∀ b ∈ M.bases, u ∈ b → (b ∩ rem).card = M.rank - 1 → insert u (b ∩ rem) = b :=
    fun b hb ub hc => eq_of_subset_of_card_le (insert_subset_iff.2 ⟨ub, inter_subset_left⟩) (by
           rw [card_insert_of_notMem fun h => w (mem_inter.1 h).2, hc, q4 M hb]; omega)
   have e1 := l b1 hb1 u1 (by omega); have e2 := l b2 hb2 u2 (by omega)
   have h7 : rem \ b1.erase u = b2 ∩ rem := Finset.ext fun e => by
    by_cases er : e ∈ rem
    · have hf : e ≠ u := fun h => w (h ▸ er)
      have := q e er; by_cases eb : e ∈ b1 <;> simp_all
    · simp [er]
   exact mem_filter.2 ⟨mem_powerset.2 fun e he => (mem_inter.1
    ((mem_insert.1 (e1.symm ▸ mem_of_mem_erase he)).resolve_left
      (ne_of_mem_erase he))).2, by rwa [insert_erase u1], by rwa [h7, e2]⟩)
  (fun ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb he => by
   obtain ⟨ma, ua1, ua2, ha'⟩ := mem_filter.1 ha; obtain ⟨mb, ub1, ub2, hb'⟩ := mem_filter.1 hb
   have e1 : a1 = b1 := (insert_erase ua1).symm.trans
    ((congrArg (insert u) he).trans (insert_erase ub1))
   subst e1; refine Prod.ext rfl ?_
   have h2 : ∀ c ∈ M.bases, u ∈ c → (∀ e ∈ rem, (e ∈ a1) ≠ (e ∈ c)) → c = insert u (rem \ a1) :=
    fun c hc uc h' => (eq_of_subset_of_card_le (insert_subset_iff.2 ⟨uc,
      fun e he => by obtain ⟨er, ea⟩ := mem_sdiff.1 he; have := h' e er; tauto⟩) (by
      rw [card_insert_of_notMem fun h => w (mem_sdiff.1 h).1, q4 M hc]
      have := card_sdiff_add_card_inter rem a1; have hl : (rem ∩ a1).card + 1 ≤ M.rank := by
        rw [← q4 M (mem_product.1 ma).1, ← card_insert_of_notMem fun h => w (mem_inter.1 h).1]
        exact card_le_card (insert_subset_iff.2 ⟨ua1, inter_subset_right⟩)
      omega)).symm
   rw [h2 a2 (mem_product.1 ma).2 ua2 ha', h2 b2 (mem_product.1 mb).2 ub2 hb'])
  fun A hA => by
   obtain ⟨hAp, h1, h2⟩ := mem_filter.1 hA; have h8 := mem_powerset.1 hAp
   have h9 : u ∉ A := fun h => w (h8 h)
   exact ⟨(insert u A, insert u (rem \ A)), mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩,
    mem_insert_self u A, mem_insert_self u _, fun e er => by
      have : e ≠ u := fun h => w (h ▸ er)
      by_cases eA : e ∈ A
      · simp [this, eA]
      · intro h; exact eA ((mem_insert.1 (by
         rw [h]; exact (mem_insert_of_mem (mem_sdiff.2 ⟨er, eA⟩)))).resolve_left this)⟩,
    erase_insert h9⟩).trans
  (j1 S (rem \ ·) fun A hA => by
   obtain ⟨hAp, h1, h2⟩ := mem_filter.1 hA
   have h0 := Finset.sdiff_sdiff_eq_self (mem_powerset.1 hAp)
   refine ⟨mem_filter.2 ⟨mem_powerset.2 sdiff_subset, h2, h0.symm ▸ h1⟩, h0, fun he => ?_⟩
   obtain ⟨z, hz⟩ := card_pos.1 (by omega : 0 < rem.card)
   by_cases zA : z ∈ A; exacts [(mem_sdiff.1 (he ▸ zA)).2 zA,
    zA (he.symm ▸ mem_sdiff.2 ⟨hz, zA⟩)]).symm
private theorem gb (M : FinMatroid E) (hE : Fintype.card E = 2 * M.rank) {x y : E} (b1 b2 : Bool) :
  ((M.bases ×ˢ M.bases).filter fun bc =>
   (if b1 then x ∈ bc.2 else x ∈ bc.1) ∧ (if b2 then y ∈ bc.2 else y ∈ bc.1) ∧
   ∀ e ∈ (univ.erase x).erase y, (e ∈ bc.1) ≠ (e ∈ bc.2)).card =
  (M.baseCobase.filter fun B =>
   (if b1 then x ∉ B else x ∈ B) ∧ (if b2 then y ∉ B else y ∈ B)).card := by
 have t : ∀ A ∈ M.bases, ∀ B ∈ M.bases,
   (if b1 then x ∈ B else x ∈ A) → (if b2 then y ∈ B else y ∈ A) →
   (∀ e ∈ (univ.erase x).erase y, (e ∈ A) ≠ (e ∈ B)) → B = univ \ A :=
  fun A hA B hB hx hy q => by
   have hu : A ∪ B = univ := Finset.eq_univ_of_forall fun w => by
    by_cases wx : w = x; · subst wx; cases b1 <;> simp_all
    by_cases wy : w = y; · subst wy; cases b2 <;> simp_all
    have := q w (by simp [wx, wy]); by_cases wA : w ∈ A <;> simp_all
   have c := card_union_add_card_inter A B; rw [hu, card_univ, hE, q4 M hA, q4 M hB] at c
   have hi := card_eq_zero.1 (show (A ∩ B).card = 0 by omega)
   exact eq_of_subset_of_card_le (fun z hz => mem_sdiff.2 ⟨mem_univ z,
    fun zA => notMem_empty z (hi ▸ mem_inter.2 ⟨zA, hz⟩)⟩)
    (by
     rw [card_sdiff_of_subset (subset_univ A), card_univ, hE, q4 M hA, q4 M hB]; omega)
 exact card_bij (fun bc _ => bc.1) (fun ⟨A, B⟩ h => by
   obtain ⟨hm, hx, hy, q⟩ := mem_filter.1 h; obtain ⟨hA, hB⟩ := mem_product.1 hm
   have hc := t A hA B hB hx hy q; subst hc; exact mem_filter.2 ⟨mem_filter.2 ⟨hA, hB⟩,
    by cases b1 <;> simpa using hx, by cases b2 <;> simpa using hy⟩)
  (fun ⟨A, B1⟩ h1 ⟨_, B2⟩ h2 he => by
   dsimp only at he; subst he; obtain ⟨m1, x1, y1, a1⟩ := mem_filter.1 h1
   obtain ⟨m2, x2, y2, a2⟩ := mem_filter.1 h2
   exact Prod.ext rfl ((t A (mem_product.1 m1).1 B1 (mem_product.1 m1).2 x1 y1 a1).trans
    (t A (mem_product.1 m2).1 B2 (mem_product.1 m2).2 x2 y2 a2).symm))
  fun A hA => by
   obtain ⟨hAm, hx, hy⟩ := mem_filter.1 hA; obtain ⟨h1, h2⟩ := mem_filter.1 hAm
   exact ⟨(A, univ \ A), mem_filter.2 ⟨mem_product.2 ⟨h1, h2⟩,
    by cases b1 <;> simpa using hx, by cases b2 <;> simpa using hy,
    fun e _ => by by_cases eA : e ∈ A <;> simp [eA]⟩, rfl⟩
private def pai (M : FinMatroid E) : FinMatroid (E × Bool) where
 bases := (M.bases ×ˢ M.bases).image (fun p =>
  p.1.map ⟨fun e => (e, false), fun _ _ h => (mk.inj h).1⟩ ∪
  p.2.map ⟨fun e => (e, true), fun _ _ h => (mk.inj h).1⟩)
 nonempty := (g7 M).1
 exchange := (g7 M).2
end

/-- Universal Lorentzian base-cobase minor log-concavity: for every finite matroid `M` of rank
`r ≥ 2` on a `2r`-element ground set `E` and every pair of distinct elements `x, y ∈ E`,
`4 * Δ((M / x) \ y) * Δ((M / y) \ x) ≤ Δ(M)^2`. -/
theorem bcCount_sq_ge_four_mul_minor {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (hr : 2 ≤ M.rank) (hE : Fintype.card E = 2 * M.rank)
    {x y : E} (hxy : x ≠ y) :
    4 * M.cdMinorCount x y * M.cdMinorCount y x ≤ M.bcCount ^ 2 := by
 let ef : E ↪ E × Bool := ⟨(·, false), fun _ _ h => (mk.inj h).1⟩
 let et : E ↪ E × Bool := ⟨(·, true), fun _ _ h => (mk.inj h).1⟩
 let N : FinMatroid (E × Bool) := pai M
 have hh : ∀ {b1 b2}, b1 ∈ M.bases → b2 ∈ M.bases → (b1.map ef ∪ b2.map et).card = 2 * M.rank :=
  fun hb1 hb2 => by
    rw [card_union_of_disjoint (disjoint_left.2 fun _ h1 h2 => by
      obtain ⟨_, _, e1⟩ := mem_map.1 h1; obtain ⟨_, _, e2⟩ := mem_map.1 h2
      exact Bool.noConfusion (mk.inj (e1.trans e2.symm)).2),
      card_map, card_map, q4 M hb1, q4 M hb2]; omega
 have hy : N.rank = 2 * M.rank := by
  obtain ⟨B0, hB0⟩ := M.nonempty
  exact (q4 N (mem_image.2 ⟨(B0, B0), mem_product.2 ⟨hB0, hB0⟩, rfl⟩)).symm.trans (hh hB0 hB0)
 let rem := (univ.erase x).erase y
 have hi : rem.card = 2 * M.rank - 2 := by
  rw [card_erase_of_mem (by simp [hxy.symm]), card_erase_of_mem (mem_univ x), card_univ, hE]; omega
 let l := rem.toList
 have u0 : l.length = 2 * M.rank - 2 := (length_toList rem).trans hi
 let vd : E → ℝ → E × Bool → ℝ := fun e t p => (if p.1 = e then 1 else 0) + t
 let vs : ℝ → List (E × Bool → ℝ) := fun t => l.map (vd · t)
 let o : E → E × Bool → ℝ := fun u p => if p.1 = u then 1 else 0
 let H : ℝ → Matrix (E × Bool) (E × Bool) ℝ := fun t => kk N (vs t) fun _ => 1
 have h5 : ∀ t : ℝ, 0 < t → dotProduct (o x) ((H t).mulVec (o x)) *
    dotProduct (o y) ((H t).mulVec (o y)) ≤ (dotProduct (o x) ((H t).mulVec (o y))) ^ 2 :=
  fun t ht => by
    have hj : ∀ v ∈ vs t, ∀ p, 0 < v p := fun v hv p => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.1 hv; dsimp [vd]; split_ifs <;> linarith
    by_cases hp : 0 < dotProduct (o y) ((H t).mulVec (o y))
    · exact pa9 (2 * M.rank) (by omega) N hy (vs t) (by
       have hv : (vs t).length = l.length := List.length_map _; omega) hj _
       (fun _ => one_pos) _ _ hp
    · have h0 : dotProduct (o y) ((H t).mulVec (o y)) = 0 := le_antisymm (not_lt.1 hp)
       (sum_nonneg fun j _ => mul_nonneg (by dsimp [o]; split_ifs <;> norm_num)
        (sum_nonneg fun k _ => mul_nonneg (by
         simp only [H, kk]; split_ifs; · exact le_rfl
         exact sum_nonneg fun _ _ => g1 _ _ _ (fun v hv p => (hj v hv p).le) fun _ => zero_le_one)
         (by dsimp [o]; split_ifs <;> norm_num)))
      rw [h0, mul_zero]; exact sq_nonneg _
 have hf : ∀ u w, Continuous fun t => dotProduct u ((H t).mulVec w) := fun u w =>
  continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_finsetSum _ fun k _ =>
    Continuous.mul (by
      simp only [H, kk]; split_ifs; · exact continuous_const
      refine continuous_finsetSum _ fun B _ => ?_
      have he : ∀ t, vs t = List.ofFn fun i : Fin l.length => vd l[i.1] t := fun t =>
       List.ext_getElem (by simp [vs]) fun _ _ _ => by simp [vs]
      simp_rw [he]; exact f8 l.length _ _
       fun _ _ => continuous_const.add continuous_id) continuous_const)
 have h0 : dotProduct (o x) ((H 0).mulVec (o x)) * dotProduct (o y) ((H 0).mulVec (o y)) ≤
    (dotProduct (o x) ((H 0).mulVec (o y))) ^ 2 :=
  (isClosed_le ((hf _ _).mul (hf _ _)) ((hf _ _).pow 2)).mem_of_tendsto
    tendsto_one_div_add_atTop_nhds_zero_nat
    (Filter.Eventually.of_forall fun n => h5 _ (one_div_pos.2 (Nat.cast_add_one_pos n)))
 have h6 : ∀ p q : E × Bool, p ≠ q → p.1 ∉ rem → q.1 ∉ rem →
    H 0 p q = (((M.bases ×ˢ M.bases).filter fun bc =>
      (if p.2 then p.1 ∈ bc.2 else p.1 ∈ bc.1) ∧ (if q.2 then q.1 ∈ bc.2 else q.1 ∈ bc.1) ∧
      ∀ e ∈ rem, (e ∈ bc.1) ≠ (e ∈ bc.2)).card : ℝ) := fun p q ho hq hu => by
  simp only [H, kk, ho, ↓reduceIte, show vs 0 = l.map fun e r => if r.1 = e then 1 else 0
    by simp [vs, vd], sum_filter]
  change ∑ B ∈ (pai M).bases, _ = _; dsimp only [pai]
  rw [sum_image fun ⟨a1, a2⟩ _ ⟨b1, b2⟩ _ h => Prod.ext
      (Finset.ext fun z => by have hz := Finset.ext_iff.1 h (z, false); rwa [kd, kd] at hz)
      (Finset.ext fun z => by have hz := Finset.ext_iff.1 h (z, true); rwa [kd, kd] at hz),
    ← sum_boole]
  refine sum_congr rfl fun ⟨b1, b2⟩ u2 => ?_
  obtain ⟨hb1, hb2⟩ := mem_product.1 u2; have mp := kd b1 b2 p.1 p.2; have mq := kd b1 b2 q.1 q.2
  let B := b1.map ef ∪ b2.map et
  by_cases h3 : p ∈ B ∧ q ∈ B
  · rw [if_pos h3, fj l (nodup_toList rem) _ (by
      rw [card_erase_of_mem (mem_erase.2 ⟨ho.symm, h3.2⟩),
       card_erase_of_mem h3.1, hh hb1 hb2, u0]; omega)]
    refine ite_congr (propext ⟨fun h => ⟨mp.1 h3.1, mq.1 h3.2, fun e er => ?_⟩,
      fun ⟨_, _, h⟩ e el => ?_⟩) (fun _ => rfl) (fun _ => rfl)
    · have hm : ∀ b, (e, b) ∈ (B.erase p).erase q ↔ (e, b) ∈ B := fun b => by
       rw [mem_erase, mem_erase]
       exact ⟨fun h => h.2.2, fun hb => ⟨fun he => hu (he ▸ er), fun he => hq (he ▸ er), hb⟩⟩
      have := h e (mem_toList.2 er); rwa [hm false, hm true, kd, kd] at this
    · have er := mem_toList.1 el
      have hm : ∀ b, (e, b) ∈ (B.erase p).erase q ↔ (e, b) ∈ B := fun b => by
       rw [mem_erase, mem_erase]
       exact ⟨fun h => h.2.2, fun hb => ⟨fun he => hu (he ▸ er), fun he => hq (he ▸ er), hb⟩⟩
      rw [hm false, hm true, kd, kd]; exact h e er
  · rw [if_neg h3, if_neg fun h : _ ∧ _ ∧ _ => h3 ⟨mp.2 h.1, mq.2 h.2.1⟩]
 have h7 : ∀ u v : E, dotProduct (o u) ((H 0).mulVec (o v)) =
    H 0 (u, false) (v, false) + H 0 (u, false) (v, true) +
    H 0 (u, true) (v, false) + H 0 (u, true) (v, true) := fun u v => by
  have hs : ∀ (a : E) (g : E × Bool → ℝ),
      ∑ p, o a p * g p = g (a, false) + g (a, true) := fun a g => by
    rw [← sum_subset (subset_univ {(a, false), (a, true)}) fun ⟨c, b⟩ _ h => by
      simp [o, show c ≠ a from fun e => h (by subst e; cases b <;> simp)],
      sum_pair (by simp)]; simp [o]
  simp only [dotProduct, mulVec, hs]
  simp_rw [mul_comm (H 0 _ _)]; simp only [hs]; ring
 have hl : ∀ u v, u ≠ v → (univ.erase u).erase v = rem →
    dotProduct (o u) ((H 0).mulVec (o u)) = 4 * (M.cdMinorCount u v : ℝ) :=
  fun u v u3 hw => by
    have hn : u ∉ rem := by rw [← hw]; simp
    have hd := pao M hr u3 hi hw; have hs : H 0 (u, true) (u, false) = H 0 (u, false) (u, true) :=
      congrArg (fun K => K (u, false) (u, true)) (pa7 N (vs 0) fun _ => 1)
    rw [h7, show H 0 (u, false) (u, false) = 0 by simp [H, kk],
      show H 0 (u, true) (u, true) = 0 by simp [H, kk], hs,
      h6 (u, false) (u, true) (by simp) hn hn]
    simp only [Bool.false_eq_true, ↓reduceIte, hd, Nat.cast_mul, Nat.cast_ofNat]; ring
 have u1 : dotProduct (o x) ((H 0).mulVec (o y)) = 2 * (M.bcCount : ℝ) := by
  have h8 : x ∉ rem := by simp [rem]
  have h9 : y ∉ rem := by simp [rem]
  have ha : ∀ b1 b2 : Bool, (x, b1) ≠ (y, b2) := fun _ _ h => hxy (mk.inj h).1
  rw [h7, h6 _ _ (ha _ _) h8 h9, h6 _ _ (ha _ _) h8 h9,
    h6 _ _ (ha _ _) h8 h9, h6 _ _ (ha _ _) h8 h9]
  rw [gb M hE false false, gb M hE false true, gb M hE true false, gb M hE true true]
  simp only [Bool.false_eq_true, ↓reduceIte]; have h1 : ∀ P : Finset E → Prop, [DecidablePred P] →
      (M.baseCobase.filter fun B => P B ∧ y ∈ B).card +
      (M.baseCobase.filter fun B => P B ∧ y ∉ B).card = (M.baseCobase.filter P).card :=
    fun P _ => by
     simpa [filter_filter] using
      card_filter_add_card_filter_not (s := M.baseCobase.filter P) (y ∈ ·)
  have hg : (M.baseCobase.filter fun B => x ∈ B ∧ y ∈ B).card +
      (M.baseCobase.filter fun B => x ∈ B ∧ y ∉ B).card +
      (M.baseCobase.filter fun B => x ∉ B ∧ y ∈ B).card +
      (M.baseCobase.filter fun B => x ∉ B ∧ y ∉ B).card = 2 * M.bcCount := by
    have := h1 (x ∈ ·); have := h1 (x ∉ ·)
    have := card_filter_add_card_filter_not (s := M.baseCobase) (x ∈ ·)
    have := qn M (by omega); omega
  have ht : ((M.baseCobase.filter fun B => x ∈ B ∧ y ∈ B).card : ℝ) +
      ((M.baseCobase.filter fun B => x ∈ B ∧ y ∉ B).card : ℝ) +
      ((M.baseCobase.filter fun B => x ∉ B ∧ y ∈ B).card : ℝ) +
      ((M.baseCobase.filter fun B => x ∉ B ∧ y ∉ B).card : ℝ) = 2 * (M.bcCount : ℝ) := by
    exact_mod_cast hg
  linarith
 rw [hl x y hxy rfl, hl y x hxy.symm erase_right_comm, u1] at h0
 exact_mod_cast (show (4 : ℝ) * M.cdMinorCount x y * M.cdMinorCount y x ≤ (M.bcCount : ℝ) ^ 2
  by linarith)

/-- Universal exponential base-cobase lower bound via Lorentzian minor log-concavity: every
finite matroid `M` of rank `r ≥ 1` with a complementary basis pair satisfies `2^(r - 1) ≤ Δ(M)`. -/
theorem bcCount_ge_two_pow {E : Type} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (hr : 1 ≤ M.rank) (hpos : 0 < M.bcCount) :
    2 ^ (M.rank - 1) ≤ M.bcCount := by
 suffices ∀ r, 1 ≤ r → ∀ {α : Type} [DecidableEq α] [Fintype α] (N : FinMatroid α),
    N.rank = r → 0 < N.bcCount → 2 ^ (r - 1) ≤ N.bcCount from this M.rank hr M rfl hpos
 intro r; induction r using Nat.strong_induction_on with
 | h r ih =>
  intro hr' α _ _ N c o; by_cases l : r = 1; · subst l; omega
  have hE := qj N o; by_cases ht : ∃ S : Finset α, S.Nonempty ∧ S ≠ univ ∧ S.card = 2 * N.rk S
  · obtain ⟨S, hSn, hSp, hSc⟩ := ht
    have q := c7 N hSn hSp hSc; have := card_pos.2 hSn
    have h0 : N.rk S < r := lt_of_le_of_ne (c ▸ z6 N S) fun h => hSp (eq_univ_of_card S (by omega))
    have h1 := ih (N.rk S) h0 (by omega) (N.restrict S) (f6 N S)
     (by by_contra h; simp [eq_zero_of_not_pos h] at q; omega)
    have h2 := ih (r - N.rk S) (by omega) (by omega) (N.contract S) (by rw [g6, c])
     (by by_contra h; simp [eq_zero_of_not_pos h] at q; omega)
    calc
     2 ^ (r - 1) = 2 ^ (1 + (N.rk S - 1) + (r - N.rk S - 1)) := by congr 1; omega
     _ = 2 * 2 ^ (N.rk S - 1) * 2 ^ (r - N.rk S - 1) := by rw [pow_add, pow_add, pow_one]
     _ ≤ 2 * (N.restrict S).bcCount * (N.contract S).bcCount :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
     _ = N.bcCount := q.symm
  · have t : ∀ S : Finset α, S.Nonempty → S ≠ univ → S.card < 2 * N.rk S :=
     fun S h1 h2 => lt_of_le_of_ne ((gl N hE).1 o S) fun h => ht ⟨S, h1, h2, h⟩
    have w : ∀ {G : FinMatroid α} {C : Finset α}, G.IsCircuit C → G.rk C < C.card :=
     fun hC => lt_of_le_of_ne (kz _ _) fun h => hC.1 ((q3 _ _).2 h)
    have hs : N.IsSimple := fun C hC => by
     by_contra h; have := w hC; have := t C (ky N hC) fun hu => by
      have := hu ▸ card_univ (α := α); omega
     omega
    have hcs : N.IsCosimple := fun K hK => by
     by_contra h; have := w hK; have hd := cc N K; have hc := card_sdiff_of_subset (subset_univ K)
     rw [card_univ] at hc; have := t (univ \ K) (card_pos.1 (by omega)) fun hu => by
      obtain ⟨z, hz⟩ := ky N.dual hK; exact (mem_sdiff.1 (hu ▸ mem_univ z)).2 hz
     omega
    obtain ⟨x, y, hxy⟩ := Fintype.exists_pair_of_one_lt_card (α := α) (by omega)
    have hm : ∀ u v (h : u ≠ v), 2 ^ (r - 2) ≤ N.cdMinorCount u v := fun u v h => by
     rw [← gd N h (by omega) (q5 N hs u) (qc N hcs u v)]
     simpa [show r - 1 - 1 = r - 2 by omega] using ih (r - 1) (by omega) (by omega)
      (N.cdMinor u v) (by
       rw [jf N h (q5 N hs u) (qc N hcs u v), c])
      (ku N hE (by omega) hs hcs t h)
    refine (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).1 ?_
    calc
     (2 ^ (r - 1)) ^ 2 = 4 * 2 ^ (r - 2) * 2 ^ (r - 2) := by
        rw [show r - 1 = r - 2 + 1 by omega, pow_succ']; ring
     _ ≤ 4 * N.cdMinorCount x y * N.cdMinorCount y x :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 (hm x y hxy)) (hm y x hxy.symm)
     _ ≤ N.bcCount ^ 2 := bcCount_sq_ge_four_mul_minor N (by omega) hE hxy
private theorem p3c {α : Type*} [DecidableEq α] (a b c : α) :
  ({a, b, c} : Finset α) = {b, c, a} := by
 ext z; simp only [mem_insert, mem_singleton]; tauto
private theorem p3s {α : Type*} [DecidableEq α] (a b c : α) :
  ({a, b, c} : Finset α) = {a, c, b} := by
 ext z; simp only [mem_insert, mem_singleton]; tauto
private theorem p3f {α : Type*} [DecidableEq α] (a b c : α) :
  ({a, b, c} : Finset α) = {b, a, c} := by
 ext z; simp only [mem_insert, mem_singleton]; tauto

/-! ## Section 4: Graphic Matroids, Hub-Path Multigraphs, Wheels, and Whirls -/

private def q7 {r : ℕ} (i : Fin r) : Fin r :=
 ⟨(i.1 + 1) % r, mod_lt _ (Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ i)))⟩
private def qw {r : ℕ} (i : Fin r) : Fin r :=
 ⟨(i.1 + r - 1) % r, mod_lt _ (Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ i)))⟩
private theorem zq {r : ℕ} (hr : 1 ≤ r) (i : Fin r) : q7 (qw i) = i := by
 ext; simp only [q7, qw]; rcases Nat.eq_zero_or_pos i.1 with hi | hi
 · rw [hi, zero_add, mod_eq_of_lt (by omega : r - 1 < r),
    show r - 1 + 1 = r from by omega, mod_self]
 · have w := i.isLt
   rw [show i.1 + r - 1 = (i.1 - 1) + r from by omega, add_mod_right,
    mod_eq_of_lt (by omega : i.1 - 1 < r), show i.1 - 1 + 1 = i.1 from by omega,
    mod_eq_of_lt w]
private theorem kg {r : ℕ} (hr : 1 ≤ r) (i : Fin r) : qw (q7 i) = i := by
 ext; simp only [q7, qw]; by_cases w : i.1 + 1 = r
 · rw [w, mod_self, zero_add, mod_eq_of_lt (by omega)]; omega
 · have q := i.isLt
   rw [mod_eq_of_lt (by omega : i.1 + 1 < r), show i.1 + 1 + r - 1 = i.1 + r from by omega,
    add_mod_right, mod_eq_of_lt q]
private theorem k7 {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : q7 i ≠ i := fun h => by
 have hv : (i.1 + 1) % r = i.1 := congrArg Fin.val h; by_cases hlast : i.1 + 1 = r
 · rw [hlast, mod_self] at hv; omega
 · rw [mod_eq_of_lt (by have := i.isLt; omega)] at hv; omega
private theorem jr {r : ℕ} (hr : 2 ≤ r) (i : Fin r) : qw i ≠ i := fun h =>
 k7 hr (qw i) (by rw [zq (r := r) (by omega) i, h])
private theorem gf {r : ℕ} (hr : 3 ≤ r) (i : Fin r) : q7 i ≠ qw i := fun h => by
 have hv : (i.1 + 1) % r = (i.1 + r - 1) % r := congrArg Fin.val h; by_cases h0 : i.1 = 0
 · rw [h0, zero_add, zero_add, mod_eq_of_lt (by omega), mod_eq_of_lt (by omega)] at hv; omega
 · have hlt := i.isLt
   rw [show i.1 + r - 1 = (i.1 - 1) + r from by omega, add_mod_right,
     mod_eq_of_lt (by omega : i.1 - 1 < r)] at hv
   by_cases hlast : i.1 + 1 = r
   · rw [hlast, mod_self] at hv; omega
   · rw [mod_eq_of_lt (by omega : i.1 + 1 < r)] at hv; omega
private theorem paa {r : ℕ} (hr : 1 ≤ r) : Injective (@q7 r) :=
 fun a b h => by simpa [kg hr] using congrArg qw h
private theorem pas {r : ℕ} (hr : 1 ≤ r) : Injective (@qw r) :=
 fun a b h => by simpa [zq hr] using congrArg q7 h

/-- Undirected edge-adjacency induced by an endpoint map `ends : E → V × V` and edge subset `B`. -/
def gAdj {V E : Type*} (ends : E → V × V) (B : Finset E) (a b : V) : Prop :=
  ∃ e ∈ B, ends e = (a, b) ∨ ends e = (b, a)

/-- Spanning connectivity of an edge subset `B` for an endpoint map `ends : E → V × V`. -/
def gConn {V E : Type*} (ends : E → V × V) (B : Finset E) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (gAdj ends B) u v
private theorem paj {V E : Type*} {ends : E → V × V} {B : Finset E} {a b : V}
  (h : gAdj ends B a b) : gAdj ends B b a :=
 let ⟨e, he, hor⟩ := h; ⟨e, he, hor.symm⟩
private theorem kt {V E : Type*} {ends : E → V × V} {B : Finset E} {a b : V}
 (h : ReflTransGen (gAdj ends B) a b) : ReflTransGen (gAdj ends B) b a :=
by
 induction h with
 | refl => exact ReflTransGen.refl
 | tail _ hbc ih => exact (ReflTransGen.single (paj hbc)).trans ih
private theorem zt {V E : Type*} {ends : E → V × V} {B1 B2 : Finset E}
  (w : B1 ⊆ B2) {a b : V} (h : ReflTransGen (gAdj ends B1) a b) :
  ReflTransGen (gAdj ends B2) a b := by
 induction h with
 | refl => exact ReflTransGen.refl
 | tail _ hab ih => obtain ⟨e, he, ho⟩ := hab; exact ih.tail ⟨e, w he, ho⟩
private theorem k6 {V E : Type*} {ends : E → V × V} {B : Finset E} (v0 : V)
  (h : ∀ v : V, ReflTransGen (gAdj ends B) v0 v) : gConn ends B :=
 fun u v => (kt (h u)).trans (h v)
private noncomputable def kh {V E : Type*} [Fintype V] (ends : E → V × V) (B : Finset E)
  (u : V) : Finset V :=
 @Finset.filter V (ReflTransGen (gAdj ends B) u) (fun _ => Classical.dec _) univ
private theorem jm {V E : Type*} [Fintype V] {ends : E → V × V} {B : Finset E} {u v : V} :
  v ∈ kh ends B u ↔ ReflTransGen (gAdj ends B) u v := by
 unfold kh; rw [@mem_filter]; exact and_iff_right (mem_univ v)
private theorem qf {V E : Type*} [Fintype V] {ends : E → V × V} {B : Finset E}
   {u v : V} : kh ends B u = kh ends B v ↔ ReflTransGen (gAdj ends B) u v := by
 constructor
 · intro h; exact jm.1 (h ▸ jm.2 ReflTransGen.refl)
 · intro h; ext w; simp only [jm]
   exact ⟨fun q => (kt h).trans q, fun t => h.trans t⟩
private theorem fk {V E : Type*} [DecidableEq E] {ends : E → V × V} {A : Finset E} {e : E} {u v : V}
  (h : ReflTransGen (gAdj ends (insert e A)) u v) :
  ReflTransGen (gAdj ends A) u v ∨
  (ReflTransGen (gAdj ends A) u (ends e).1 ∧ ReflTransGen (gAdj ends A) (ends e).2 v) ∨
  (ReflTransGen (gAdj ends A) u (ends e).2 ∧ ReflTransGen (gAdj ends A) (ends e).1 v) := by
 induction h with
 | refl => exact inl ReflTransGen.refl
 | @tail b c _ hbc ih =>
  obtain ⟨f, hf, hfc⟩ := hbc; rcases mem_insert.1 hf with rfl | hfA
  · have q : (b = (ends f).1 ∧ c = (ends f).2) ∨ (b = (ends f).2 ∧ c = (ends f).1) := by
      rcases hfc with h | h
      · exact inl ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
      · exact inr ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩
    rcases q with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hc]
      rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact inr (inl ⟨hb ▸ h1, ReflTransGen.refl⟩)
      · exact inr (inl ⟨h1, ReflTransGen.refl⟩)
      · exact inl h1
    · rw [hc]
      rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact inr (inr ⟨hb ▸ h1, ReflTransGen.refl⟩)
      · exact inl h1
      · exact inr (inr ⟨h1, ReflTransGen.refl⟩)
  · have w : gAdj ends A b c := ⟨f, hfA, hfc⟩
    rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact inl (h1.tail w)
    · exact inr (inl ⟨h1, h2.tail w⟩)
    · exact inr (inr ⟨h1, h2.tail w⟩)
private theorem gn {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E]
   (ends : E → V × V) (A : Finset E) (e : E) :
   let S1 := univ.image (kh ends A)
   let S2 := univ.image (kh ends (insert e A))
   S1.card ≤ S2.card + 1 ∧
     (kh ends A (ends e).1 ≠ kh ends A (ends e).2 → S2.card + 1 = S1.card) := by
 intro S1 S2; let a := (ends e).1; let b := (ends e).2
 let rem := (S1.erase (kh ends A a)).erase (kh ends A b)
 let S2' := S2.erase (kh ends (insert e A) a)
 let f : Finset V → Finset V := fun C =>
   if hC : C.Nonempty then kh ends (insert e A) hC.choose else ∅
 have c : rem.card = S2'.card := card_bij (fun C _ => f C) (fun C hC => by
     obtain ⟨u, _, rfl⟩ := mem_image.1 (mem_of_mem_erase (mem_of_mem_erase hC))
     have hne : (kh ends A u).Nonempty := ⟨u, jm.2 ReflTransGen.refl⟩
     have o := (qf.2 (jm.1 hne.choose_spec)).symm; simp only [f, dif_pos hne]
     refine mem_erase.2 ⟨fun heq => ?_, mem_image_of_mem _ (mem_univ _)⟩
     rcases fk (qf.1 heq) with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
     · exact ne_of_mem_erase (mem_of_mem_erase hC) (o ▸ qf.2 h1)
     · exact ne_of_mem_erase (mem_of_mem_erase hC) (o ▸ qf.2 h1)
     · exact ne_of_mem_erase hC (o ▸ qf.2 h1))
   (fun C1 h1 C2 h2 heq => by
     obtain ⟨u1, _, rfl⟩ := mem_image.1 (mem_of_mem_erase (mem_of_mem_erase h1))
     obtain ⟨u2, _, rfl⟩ := mem_image.1 (mem_of_mem_erase (mem_of_mem_erase h2))
     have q : (kh ends A u1).Nonempty := ⟨u1, jm.2 ReflTransGen.refl⟩
     have t : (kh ends A u2).Nonempty := ⟨u2, jm.2 ReflTransGen.refl⟩
     simp only [f, dif_pos q, dif_pos t] at heq; have l := (qf.2 (jm.1 q.choose_spec)).symm
     have h0 := (qf.2 (jm.1 t.choose_spec)).symm; rcases fk (qf.1 heq) with hr | ⟨hr, _⟩ | ⟨hr, _⟩
     · rw [← l, ← h0]; exact qf.2 hr
     · exact (ne_of_mem_erase (mem_of_mem_erase h1) (l.symm.trans (qf.2 hr))).elim
     · exact (ne_of_mem_erase h1 (l.symm.trans (qf.2 hr))).elim)
   (fun K hK => by
     obtain ⟨u, _, rfl⟩ := mem_image.1 (mem_of_mem_erase hK); have w := ne_of_mem_erase hK
     have h3 : kh ends A u ≠ kh ends A a := fun h => w (qf.2 (zt (subset_insert e A) (qf.1 h)))
     have h5 : kh ends A u ≠ kh ends A b := fun h => w (qf.2 ((zt (subset_insert e A) (qf.1 h)).tail
        ⟨e, mem_insert_self e A, inr rfl⟩))
     have hne : (kh ends A u).Nonempty := ⟨u, jm.2 ReflTransGen.refl⟩
     refine ⟨kh ends A u, mem_erase.2 ⟨h5, mem_erase.2 ⟨h3, mem_image_of_mem _ (mem_univ u)⟩⟩, ?_⟩
     simp only [f, dif_pos hne]; exact (qf.2 (zt (subset_insert e A) (jm.1 hne.choose_spec))).symm)
 have h7 := card_erase_add_one (show kh ends A a ∈ S1 from mem_image_of_mem _ (mem_univ a))
 have h6 := card_erase_add_one
   (show kh ends (insert e A) a ∈ S2 from mem_image_of_mem _ (mem_univ a))
 change S2'.card + 1 = S2.card at h6; refine ⟨?_, fun hne => ?_⟩
 · by_cases hm : kh ends A b ∈ S1.erase (kh ends A a)
   · have hc := card_erase_add_one hm; change rem.card + 1 = _ at hc; omega
   · have he : rem = S1.erase (kh ends A a) := erase_eq_of_notMem hm
     rw [he] at c; omega
 · have hm : kh ends A b ∈ S1.erase (kh ends A a) :=
     mem_erase.2 ⟨hne.symm, mem_image_of_mem _ (mem_univ b)⟩
   have hc := card_erase_add_one hm; change rem.card + 1 = _ at hc; omega
private theorem c8 {V E : Type*} [DecidableEq V] [Fintype V] (ends : E → V × V) (A : Finset E) :
  Fintype.card V ≤ (univ.image (kh ends A)).card + A.card := by
 classical
 induction A using Finset.induction_on with
 | empty =>
  have w : Injective (kh ends (∅ : Finset E)) := fun u v h => by
   rcases ReflTransGen.cases_tail (qf.1 h) with rfl | ⟨_, _, ⟨_, hm, _⟩⟩
   · rfl
   · exact (notMem_empty _ hm).elim
  rw [card_image_of_injective _ w, card_univ, card_empty, add_zero]
 | insert e A heA ih =>
  have hs := (gn ends A e).1; rw [card_insert_of_notMem heA]; omega
private theorem gm {V E : Type*} [DecidableEq V] [Fintype V] [Nonempty V]
  (ends : E → V × V) (B : Finset E) (hc : gConn ends B) :
  (univ.image (kh ends B)).card = 1 := by
 obtain ⟨v0⟩ := ‹Nonempty V›; have he : univ.image (kh ends B) = {kh ends B v0} := by
  ext C; simp only [mem_image, mem_univ, true_and, mem_singleton]
  exact ⟨fun ⟨u, hu⟩ => hu ▸ qf.2 (hc u v0), fun h => ⟨v0, h.symm⟩⟩
 rw [he, card_singleton]
private theorem f5 {V E : Type*} [Fintype V] (ends : E → V × V) (B : Finset E) (hc : gConn ends B) :
   Fintype.card V ≤ B.card + 1 := by
 classical
 by_cases hV : Nonempty V; swap
 · rw [Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hV)]; omega
 have h := c8 ends B; rw [gm ends B hc, add_comm] at h; exact h
private theorem pa8 {V E : Type*} [Fintype V]
  (ends : E → V × V) [Nonempty V] (A : Finset E) (hA : gConn ends A) :
  ∃ B ⊆ A, B.card + 1 = Fintype.card V ∧ gConn ends B := by
 classical
 induction A using Finset.strongInduction with
 | H A ih =>
  by_cases w : ∃ e ∈ A, gConn ends (A.erase e)
  · obtain ⟨e, heA, hAe⟩ := w
    obtain ⟨B, hBA, hBc, c⟩ := ih (A.erase e) (erase_ssubset heA) hAe
    exact ⟨B, hBA.trans (erase_subset e A), hBc, c⟩
  · refine ⟨A, Subset.rfl, ?_, hA⟩
    have q : ∀ D ⊆ A, (univ.image (kh ends D)).card + D.card = Fintype.card V := by
     intro D; induction D using Finset.induction_on with
     | empty =>
      intro _; have t : Injective (kh ends (∅ : Finset E)) := fun u v h => by
       rcases ReflTransGen.cases_tail (qf.1 h) with rfl | ⟨_, _, ⟨_, hm, _⟩⟩
       · rfl
       · exact (notMem_empty _ hm).elim
      rw [card_image_of_injective _ t, card_univ, card_empty, add_zero]
     | insert e D heD ihD =>
      intro o; have heA := o (mem_insert_self e D)
      have h0 : kh ends D (ends e).1 ≠ kh ends D (ends e).2 := fun h1 => w ⟨e, heA, fun u v => by
         have h := hA u v; induction h with
         | refl => exact ReflTransGen.refl
         | tail _ hs ihs =>
          obtain ⟨f, hfA, hfp⟩ := hs; by_cases l : f = e
          · subst l
            have hab := zt (fun z hz => mem_erase.2
             ⟨fun hz' => heD (by subst hz'; exact hz), o (mem_insert_of_mem hz)⟩)
             (qf.1 h1)
            rcases hfp with hp | hp <;> [exact (mk.inj hp).2 ▸ ihs.trans ((mk.inj hp).1 ▸ hab);
             exact (mk.inj hp).1 ▸ ihs.trans ((mk.inj hp).2 ▸ kt hab)]
          · exact ihs.tail ⟨f, mem_erase.2 ⟨l, hfA⟩, hfp⟩⟩
      have hs := (gn ends D e).2 h0; have hi := ihD fun z hz => o (mem_insert_of_mem hz)
      rw [card_insert_of_notMem heD]; omega
    have h := q A Subset.rfl; rw [gm ends A hA] at h; omega
private theorem c9 {V E : Type*} [DecidableEq V] [Fintype V]
  [Nonempty V] (ends : E → V × V) {B K : Finset E}
  (q : K ⊆ B) (o : B.card + 1 = Fintype.card V) (t : gConn ends B) :
  (univ.image (kh ends K)).card + K.card = Fintype.card V := by
 classical
 have l := c8 ends K
 classical
 have w : ∀ T : Finset E, Disjoint K T → (univ.image (kh ends K)).card ≤
    (univ.image (kh ends (K ∪ T))).card + T.card := by
  intro T; induction T using Finset.induction_on with
  | empty => intro _; simp
  | insert e T heT ih =>
   intro hd; have hs := (gn ends (K ∪ T) e).1
   have hi := ih (disjoint_of_subset_right (subset_insert e T) hd)
   rw [union_insert, card_insert_of_notMem heT]; omega
 have c := w (B \ K) disjoint_sdiff; rw [union_sdiff_of_subset q, gm ends B t,
  card_sdiff_of_subset q] at c
 have := card_le_card q; omega

/-- The spanning-tree basis family of a finite connected multigraph with endpoint map `ends`. -/
noncomputable def graphicBases {V E : Type*} [Fintype V] [DecidableEq E] [Fintype E]
    (ends : E → V × V) : Finset (Finset E) :=
  @Finset.filter (Finset E) (fun B => B.card + 1 = Fintype.card V ∧ gConn ends B)
    (fun _ => Classical.dec _) Finset.univ.powerset
private theorem qm {V E : Type*} [Fintype V] [DecidableEq E] [Fintype E]
  (ends : E → V × V) (B : Finset E) :
  B ∈ graphicBases ends ↔ B.card + 1 = Fintype.card V ∧ gConn ends B := by
 unfold graphicBases; rw [@mem_filter]
 exact and_iff_right (mem_powerset.2 (subset_univ B))

/-- A connected finite multigraph admits at least one spanning tree. -/
theorem graphicBases_nonempty {V E : Type*} [Fintype V] [DecidableEq E] [Fintype E]
    [Nonempty V] (ends : E → V × V) (hc : gConn ends Finset.univ) :
    (graphicBases ends).Nonempty := by
 obtain ⟨B, _, hcard, w⟩ := pa8 ends univ hc; exact ⟨B, (qm ends B).2 ⟨hcard, w⟩⟩

/-- The spanning-tree family of a connected finite multigraph satisfies basis exchange. -/
theorem graphicBases_exchange {V E : Type*} [Fintype V] [DecidableEq E] [Fintype E]
    [Nonempty V] (ends : E → V × V)
    ⦃B₁ B₂ : Finset E⦄ (hB₁ : B₁ ∈ graphicBases ends) (hB₂ : B₂ ∈ graphicBases ends)
    ⦃x : E⦄ (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ graphicBases ends := by
 obtain ⟨hc1, c⟩ := (qm ends B₁).mp hB₁; obtain ⟨_, h0⟩ := (qm ends B₂).mp hB₂
 have h6 : x ∈ B₁ := (mem_sdiff.1 hx).1; let B' := B₁.erase x
 let a := (ends x).1; let b := (ends x).2
 have h5 : ¬ ReflTransGen (gAdj ends B') a b := by
   intro hr; have hconn' : gConn ends B' := by
     intro u v; have h9 := c u v
     induction h9 with
     | refl => exact ReflTransGen.refl
     | tail _ hpq ih =>
       obtain ⟨e, he, hep⟩ := hpq; by_cases hex : e = x
       · subst hex
         rcases hep with h1 | h2
         · exact ih.trans ((mk.inj h1).1 ▸ (mk.inj h1).2 ▸ hr)
         · exact ih.trans ((mk.inj h2).2 ▸ (mk.inj h2).1 ▸ kt hr)
       · exact ih.tail ⟨e, mem_erase.2 ⟨hex, he⟩, hep⟩
   have hg := f5 ends B' hconn'; have hh : B'.card + 1 = B₁.card := card_erase_add_one h6
   have hv : 1 ≤ Fintype.card V := card_pos_iff.2 ⟨(ends x).1⟩; omega
 have l : ∀ v : V, ReflTransGen (gAdj ends B₂) a v → ReflTransGen (gAdj ends B') a v ∨
     ∃ y ∈ B₂, (ReflTransGen (gAdj ends B') a (ends y).1 ↔
       ¬ ReflTransGen (gAdj ends B') a (ends y).2) := by
   intro v h3
   induction h3 with
   | refl => exact inl ReflTransGen.refl
   | @tail p q _ hpq ih =>
     rcases ih with hp | hex
     · by_cases hq : ReflTransGen (gAdj ends B') a q
       · exact inl hq
       · obtain ⟨y, hy, hyp⟩ := hpq
         refine inr ⟨y, hy, ?_⟩
         rcases hyp with h1 | h2
         · obtain ⟨h1a, h1b⟩ := mk.inj h1; rw [h1a, h1b]
           exact ⟨fun _ => hq, fun _ => hp⟩
         · obtain ⟨h2a, h2b⟩ := mk.inj h2; rw [h2a, h2b]
           exact ⟨fun h => absurd h hq, fun h => absurd hp h⟩
     · exact inr hex
 obtain ⟨y, hy2, w⟩ := (l b (h0 a b)).resolve_left h5; have h7 : y ∉ B₁ := by
   intro hy; have ha : y ≠ x := fun h => (mem_sdiff.1 hx).2 (h ▸ hy2)
   have o : gAdj ends B' (ends y).1 (ends y).2 := ⟨y, mem_erase.2 ⟨ha, hy⟩, inl rfl⟩
   by_cases h1 : ReflTransGen (gAdj ends B') a (ends y).1
   · exact (w.1 h1) (h1.tail o)
   · have h2 : ReflTransGen (gAdj ends B') a (ends y).2 := of_not_not (fun hn => h1 (w.2 hn))
     exact h1 (h2.tail (paj o))
 refine ⟨y, mem_sdiff.2 ⟨hy2, h7⟩, (qm ends _).2 ⟨?_, ?_⟩⟩
 · have hb : y ∉ B' := fun h => h7 (mem_of_mem_erase h)
   rw [card_insert_of_notMem hb]
   rw [show B'.card + 1 = B₁.card from card_erase_add_one h6]; exact hc1
 · have t : ∀ v : V, ReflTransGen (gAdj ends B') a v ∨ ReflTransGen (gAdj ends B') b v := by
     intro v; have hf := c a v
     induction hf with
     | refl => exact inl ReflTransGen.refl
     | tail _ hpq ih =>
       obtain ⟨e, he, hep⟩ := hpq; by_cases hex : e = x
       · subst hex
         rcases hep with h1 | h2
         · exact inr ((mk.inj h1).2 ▸ ReflTransGen.refl)
         · exact inl ((mk.inj h2).1 ▸ ReflTransGen.refl)
       · have hs : gAdj ends B' _ _ := ⟨e, mem_erase.2 ⟨hex, he⟩, hep⟩
         rcases ih with h | h
         · exact inl (h.tail hs)
         · exact inr (h.tail hs)
   have hab' : ReflTransGen (gAdj ends (insert y B')) a b := by
     have h8 : gAdj ends (insert y B') (ends y).1 (ends y).2 := ⟨y, mem_insert_self y B', inl rfl⟩
     by_cases h1 : ReflTransGen (gAdj ends B') a (ends y).1
     · have h2b := (t (ends y).2).resolve_left (w.1 h1)
       exact ((zt (subset_insert y B') h1).tail h8).trans (zt (subset_insert y B') (kt h2b))
     · have h2 : ReflTransGen (gAdj ends B') a (ends y).2 := of_not_not (fun hn => h1 (w.2 hn))
       have h1b := (t (ends y).1).resolve_left h1
       exact ((zt (subset_insert y B') h2).tail (paj h8)).trans (zt (subset_insert y B') (kt h1b))
   refine k6 a (fun v => ?_)
   rcases t v with h | h
   · exact zt (subset_insert y B') h
   · exact hab'.trans (zt (subset_insert y B') h)

/-- The cycle (graphic) matroid of a finite connected multigraph with endpoint map `ends`. -/
noncomputable def graphicMatroid {V E : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq E] [Fintype E] [Nonempty V]
    (ends : E → V × V) (hc : gConn ends Finset.univ) : FinMatroid E where
  bases := graphicBases ends
  nonempty := graphicBases_nonempty ends hc
  exchange := graphicBases_exchange ends
private theorem pa0 {V E : Type*} [DecidableEq V] [Fintype V]
  [DecidableEq E] [Fintype E] [Nonempty V]
  (ends : E → V × V) (hc : gConn ends univ) :
  (graphicMatroid ends hc).rank = Fintype.card V - 1 := by
 obtain ⟨B, hB⟩ := (graphicMatroid ends hc).nonempty; have h1 := q4 (graphicMatroid ends hc) hB
 have h2 := ((qm ends B).1 hB).1; omega

/-! ### Circuit-Hyperplane Relaxation, Uniform Matroids, Wheels, and Whirls -/

/-- Relaxing a circuit-hyperplane `H` of a finite matroid preserves basis exchange. -/
theorem relax_exchange {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (H : Finset E)
    (hcard : H.card = M.rank)
    (hch : ∀ x ∈ H, ∀ y ∉ H, insert y (H.erase x) ∈ M.bases)
    ⦃B₁ B₂ : Finset E⦄ (hB₁ : B₁ ∈ insert H M.bases) (hB₂ : B₂ ∈ insert H M.bases)
    ⦃x : E⦄ (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ insert H M.bases := by
 have l : x ∈ B₁ := (mem_sdiff.1 hx).1; have c : x ∉ B₂ := (mem_sdiff.1 hx).2
 rcases mem_insert.1 hB₁ with rfl | h1
 · rcases mem_insert.1 hB₂ with rfl | h2
   · exact absurd l c
   · have h7 : (B₂ \ B₁).Nonempty := by
       have h8 := q4 M h2; have h1 := card_sdiff_add_card_inter B₁ B₂
       have h2' := card_sdiff_add_card_inter B₂ B₁
       have hp : 0 < (B₁ \ B₂).card := card_pos.2 ⟨x, hx⟩; rw [inter_comm] at h2'
       exact card_pos.1 (by omega)
     obtain ⟨y, hy⟩ := h7; exact ⟨y, hy, mem_insert_of_mem (hch x l y (mem_sdiff.1 hy).2)⟩
 · rcases mem_insert.1 hB₂ with rfl | h2
   · by_cases h6 : (B₁ \ B₂).card = 1
     · have h0 : (B₂ \ B₁).card = 1 := by
         have hc1 := q4 M h1; have a1 := card_sdiff_add_card_inter B₁ B₂
         have a2 := card_sdiff_add_card_inter B₂ B₁; rw [inter_comm] at a2; omega
       obtain ⟨y, t⟩ := card_eq_one.1 h0; have hy : y ∈ B₂ \ B₁ := t ▸ mem_singleton_self y
       have h3 : B₁ \ B₂ = {x} :=
         (eq_of_subset_of_card_le (singleton_subset_iff.2 hx) (by rw [card_singleton]; omega)).symm
       refine ⟨y, hy, ?_⟩
       suffices heq : insert y (B₁.erase x) = B₂ by rw [heq]; exact mem_insert_self B₂ _
       ext z; simp only [mem_insert, mem_erase]; constructor
       · rintro (rfl | ⟨hzx, o⟩)
         · exact (mem_sdiff.1 hy).1
         · by_contra hz2
           exact hzx (mem_singleton.1 (h3 ▸ mem_sdiff.2 ⟨o, hz2⟩))
       · intro hz2
         by_cases o : z ∈ B₁
         · exact inr ⟨fun h => c (h ▸ hz2), o⟩
         · exact inl (mem_singleton.1 (t ▸ mem_sdiff.2 ⟨hz2, o⟩))
     · have hgt : 1 < (B₂ \ B₁).card := by
         have hc1 := q4 M h1; have hp : 0 < (B₁ \ B₂).card := card_pos.2 ⟨x, hx⟩
         have a1 := card_sdiff_add_card_inter B₁ B₂; have a2 := card_sdiff_add_card_inter B₂ B₁
         rw [inter_comm] at a2; omega
       obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.1 hgt
       have hB' : insert x (B₂.erase u) ∈ M.bases := hch u (mem_sdiff.1 hu).1 x c
       have hgt' : 1 < (B₁ \ B₂).card := by
         have hp : 0 < (B₁ \ B₂).card := card_pos.2 ⟨x, hx⟩; omega
       obtain ⟨w, hw, hwx⟩ : ∃ w ∈ B₁ \ B₂, w ≠ x := by
         obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 hgt'
         exact if hpx : p = x then ⟨q, hq, fun h => hpq (hpx.trans h.symm)⟩ else ⟨p, hp, hpx⟩
       have hB'' : insert w (B₂.erase u) ∈ M.bases := hch u (mem_sdiff.1 hu).1 w (mem_sdiff.1 hw).2
       have hx'' : x ∈ B₁ \ insert w (B₂.erase u) := mem_sdiff.2 ⟨l, fun h => by
           rcases mem_insert.1 h with he | he
           · exact hwx he.symm
           · exact c (mem_of_mem_erase he)⟩
       obtain ⟨y, hy, hres⟩ := M.exchange h1 hB'' hx''; have _ := hB'; have _ := hv; have _ := huv
       have h5 : y ∈ B₂ := by
         rcases mem_insert.1 (mem_sdiff.1 hy).1 with rfl | h
         · exact absurd (mem_sdiff.1 hw).1 (mem_sdiff.1 hy).2
         · exact mem_of_mem_erase h
       exact ⟨y, mem_sdiff.2 ⟨h5, (mem_sdiff.1 hy).2⟩, mem_insert_of_mem hres⟩
   · obtain ⟨y, hy, hres⟩ := M.exchange h1 h2 hx
     exact ⟨y, hy, mem_insert_of_mem hres⟩

/-- The circuit-hyperplane relaxation of `M` at `H`, adjoining `H` as a new basis. -/
def relaxMatroid {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (H : Finset E) (hcard : H.card = M.rank)
    (hch : ∀ x ∈ H, ∀ y ∉ H, insert y (H.erase x) ∈ M.bases) : FinMatroid E where
  bases := insert H M.bases
  nonempty := ⟨H, Finset.mem_insert_self H M.bases⟩
  exchange := relax_exchange M H hcard hch
section
variable {E : Type*} [DecidableEq E] [Fintype E]
private theorem pae (M : FinMatroid E) (H : Finset E) (hcard : H.card = M.rank)
  (hch : ∀ x ∈ H, ∀ y ∉ H, insert y (H.erase x) ∈ M.bases) :
  (relaxMatroid M H hcard hch).rank = M.rank := by
 rw [← q4 (relaxMatroid M H hcard hch) (mem_insert_self H M.bases), hcard]
private theorem ct (M : FinMatroid E) (H : Finset E) (hpos : 0 < Fintype.card E)
  (hcard : H.card = M.rank) (q : H ∉ M.bases) (w : univ \ H ∈ M.bases)
  (hch : ∀ x ∈ H, ∀ y ∉ H, insert y (H.erase x) ∈ M.bases) :
  (relaxMatroid M H hcard hch).bcCount = M.bcCount + 1 := by
 let R := relaxMatroid M H hcard hch
 have t : univ \ (univ \ H) = H := by ext z; simp
 have c : H ≠ univ \ H := fun h => by
  obtain ⟨z⟩ := card_pos_iff.1 hpos; by_cases hz : z ∈ H
  · exact (mem_sdiff.1 (by rwa [← h])).2 hz
  · exact hz (by rw [h]; exact mem_sdiff.2 ⟨mem_univ z, hz⟩)
 have o : R.baseCobase = insert H (insert (univ \ H) M.baseCobase) := by
  ext B; simp only [R, relaxMatroid, FinMatroid.baseCobase, mem_filter, mem_insert]; constructor
  · rintro ⟨rfl | h1, h2 | h2⟩
    · exact inl rfl
    · exact inl rfl
    · right; left; ext z; have hz := Finset.ext_iff.1 h2 z
      simp only [mem_sdiff, mem_univ, true_and] at hz ⊢; tauto
    · exact inr (inr ⟨h1, h2⟩)
  · rintro (rfl | rfl | ⟨h1, h2⟩)
    · exact ⟨inl rfl, inr w⟩
    · exact ⟨inr w, inl t⟩
    · exact ⟨inr h1, inr h2⟩
 have l : H ∉ insert (univ \ H) M.baseCobase := fun h => by
  rcases mem_insert.1 h with he | hm
  · exact c he
  · exact q (mem_filter.1 hm).1
 have h0 : univ \ H ∉ M.baseCobase := fun hm => q (t ▸ (mem_filter.1 hm).2)
 have h1 := qn R hpos; have h2 := qn M hpos
 rw [o, card_insert_of_notMem l, card_insert_of_notMem h0, ← h2] at h1
 exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) (by linarith [h1])
end

/-- Basis exchange for the uniform matroid `U_{r, n}` on `Fin n`. -/
theorem uniformBases_exchange (r n : ℕ)
    ⦃B₁ B₂ : Finset (Fin n)⦄ (hB₁ : B₁ ∈ Finset.univ.powersetCard r)
    (hB₂ : B₂ ∈ Finset.univ.powersetCard r) ⦃x : Fin n⦄ (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ Finset.univ.powersetCard r := by
 have q : B₁.card = r := (mem_powersetCard.1 hB₁).2
 have t : B₂.card = r := (mem_powersetCard.1 hB₂).2; have hpos : 0 < (B₂ \ B₁).card := by
  have a1 := card_sdiff_add_card_inter B₁ B₂; have a2 := card_sdiff_add_card_inter B₂ B₁
  have hp : 0 < (B₁ \ B₂).card := card_pos.2 ⟨x, hx⟩; rw [inter_comm] at a2; omega
 obtain ⟨y, hy⟩ := card_pos.1 hpos; refine ⟨y, hy, mem_powersetCard.2 ⟨subset_univ _, ?_⟩⟩
 have w : y ∉ B₁.erase x := fun h => (mem_sdiff.1 hy).2 (mem_of_mem_erase h)
 rw [card_insert_of_notMem w]; have := card_erase_add_one (mem_sdiff.1 hx).1; omega

/-- The uniform matroid `U_{r, n}` of rank `r` on `Fin n` (`r ≤ n`). -/
def uniformMatroid (r n : ℕ) (hr : r ≤ n) : FinMatroid (Fin n) where
  bases := Finset.univ.powersetCard r
  nonempty := Finset.powersetCard_nonempty.mpr ((Finset.card_univ.trans (Fintype.card_fin
    n)).symm ▸ hr)
  exchange := uniformBases_exchange r n

/-- Endpoint map of the rank-`r` wheel graph on vertex set `Option (Fin r)` (hub `none` and rim
`some 0, …, some (r - 1)`) and edge set `Bool × Fin r` (rim `(false, i)` and spoke `(true, i)`). -/
def wheelEnds (r : ℕ) : Bool × Fin r → Option (Fin r) × Option (Fin r)
  | (false, i) =>
    (some i, some ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ i)))⟩)
  | (true, i) => (none, some i)

/-- The set of `r` rim edges `{(false, i) : i ∈ Fin r}` of the rank-`r` wheel and whirl. -/
def rimEdges (r : ℕ) : Finset (Bool × Fin r) :=
  Finset.univ.filter (fun e => e.1 = false)

/-- The set of `r` spoke edges `{(true, i) : i ∈ Fin r}` of the rank-`r` wheel and whirl. -/
def spokeEdges (r : ℕ) : Finset (Bool × Fin r) :=
  Finset.univ.filter (fun e => e.1 = true)

/-- The rank-`r` wheel graph is connected for every `r ≥ 3`. -/
theorem wheelEnds_conn (r : ℕ) : gConn (wheelEnds r) Finset.univ :=
 k6 none (fun v => by
  cases v with
  | none => exact ReflTransGen.refl
  | some i =>
   exact ReflTransGen.single ⟨(true, i), mem_univ _, inl rfl⟩)

/-- The rank-`r` wheel matroid `W_r = M(W_r)` on `Bool × Fin r` (`2r` elements), for `r ≥ 3`. -/
noncomputable def wheelMatroid (r : ℕ) (_hr : 3 ≤ r) : FinMatroid (Bool × Fin r) :=
  graphicMatroid (wheelEnds r) (wheelEnds_conn r)
private theorem qz (r : ℕ) : (rimEdges r).card = r := by
 have h : rimEdges r = univ.image (fun i : Fin r => (false, i)) := by
  ext ⟨b, i⟩; cases b <;> simp [rimEdges]
 rw [h, card_image_of_injective _ (fun _ _ h => (mk.inj h).2), card_univ, Fintype.card_fin]
private theorem jd (r : ℕ) : (spokeEdges r).card = r := by
 have h : spokeEdges r = univ.image (fun i : Fin r => (true, i)) := by
  ext ⟨b, i⟩; cases b <;> simp [spokeEdges]
 rw [h, card_image_of_injective _ (fun _ _ h => (mk.inj h).2), card_univ, Fintype.card_fin]
private theorem qa (r : ℕ) (hr : 3 ≤ r) : (wheelMatroid r hr).rank = r := by
 rw [wheelMatroid, pa0, card_option, Fintype.card_fin]; omega
private theorem cw {r : ℕ} (hr : 1 ≤ r) (i0 : Fin r) (B : Finset (Bool × Fin r))
  (o : ∀ k : Fin r, k ≠ i0 → (false, k) ∈ B) :
  ∀ u v : Fin r, ReflTransGen (gAdj (wheelEnds r) B) (some u) (some v) := by
 let s0 := q7 i0
 have l : ∀ t : ℕ, t < r → ReflTransGen (gAdj (wheelEnds r) B) (some s0)
    (some ⟨(s0.1 + t) % r, mod_lt _ (by omega)⟩) := by
  intro t
  induction t with
  | zero =>
   intro _; have : (⟨(s0.1 + 0) % r, mod_lt _ (by omega)⟩ : Fin r) = s0 := by
    ext; simp [mod_eq_of_lt s0.2]
   simp only [this]; exact ReflTransGen.refl
  | succ t ih =>
   intro ht; let w : Fin r := ⟨(s0.1 + t) % r, mod_lt _ (by omega)⟩
   have h2 : w ≠ i0 := by
    intro h; have hv : (i0.1 + 1 + t) % r = i0.1 := by
      have hc := congrArg Fin.val h; simp only [w, s0, q7] at hc; rw [mod_add_mod] at hc; exact hc
    have h1 : (i0.1 + (1 + t)) % r = i0.1 := by rwa [add_assoc] at hv
    by_cases h3 : i0.1 + (1 + t) < r
    · rw [mod_eq_of_lt h3] at h1; omega
    · have h0 : i0.1 + (1 + t) - r < r := by have := i0.isLt; omega
      rw [show i0.1 + (1 + t) = (i0.1 + (1 + t) - r) + r from by omega,
       add_mod_right, mod_eq_of_lt h0] at h1; omega
   have q : q7 w = ⟨(s0.1 + (t + 1)) % r, mod_lt _ (by omega)⟩ := by
    ext; simp only [q7, w, mod_add_mod, add_assoc]
   exact (ih (by omega)).tail ⟨(false, w), o w h2, inl (by
    change (some w, some (q7 w)) = _; rw [q])⟩
 have c : ∀ v : Fin r, ReflTransGen (gAdj (wheelEnds r) B) (some s0) (some v) := by
  intro v; let t : ℕ := (v.1 + r - s0.1) % r
  have h5 : (⟨(s0.1 + t) % r, mod_lt _ (by omega)⟩ : Fin r) = v := by
   ext; simp only [t, add_mod_mod]
   rw [show s0.1 + (v.1 + r - s0.1) = v.1 + r from by have := s0.isLt; omega,
    add_mod_right, mod_eq_of_lt v.2]
  exact h5 ▸ l t (mod_lt _ (by omega))
 exact fun u v => (kt (c u)).trans (c v)

/-- The rim of the rank-`r` wheel has cardinality equal to `rank(W_r)`. -/
theorem rimEdges_card_eq_wheel_rank (r : ℕ) (hr : 3 ≤ r) :
    (rimEdges r).card = (wheelMatroid r hr).rank := by
 rw [qz, qa]

/-- The rim of the rank-`r` wheel is a circuit-hyperplane: swapping any rim edge for any spoke
produces a wheel spanning tree. -/
theorem rimEdges_circuit_hyperplane (r : ℕ) (hr : 3 ≤ r) :
    ∀ x ∈ rimEdges r, ∀ y ∉ rimEdges r,
      insert y ((rimEdges r).erase x) ∈ (wheelMatroid r hr).bases := by
 intro ⟨bx, ix⟩ hx ⟨by', jy⟩ hy
 have q : bx = false := (mem_filter.1 hx).2; subst q; have t : by' = true := by
   cases by' with
   | false => exact absurd (show (false, _) ∈ rimEdges r from mem_filter.2 ⟨mem_univ _, rfl⟩) hy
   | true => rfl
 subst t; refine (qm (wheelEnds r) _).2 ⟨?_, ?_⟩
 · have c : (true, jy) ∉ (rimEdges r).erase (false, ix) := fun h => hy (mem_of_mem_erase h)
   rw [card_insert_of_notMem c, card_erase_of_mem hx, qz, card_option, Fintype.card_fin]; omega
 · have w := cw (by omega) ix (insert (true, jy) ((rimEdges r).erase (false, ix)))
    (fun k hk => mem_insert_of_mem (mem_erase.2
     ⟨fun h => hk (mk.inj h).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩))
   refine k6 none (fun v => ?_)
   have hj : ReflTransGen (gAdj (wheelEnds r)
     (insert (true, jy) ((rimEdges r).erase (false, ix)))) none (some jy) :=
    ReflTransGen.single ⟨(true, jy), mem_insert_self _ _, inl rfl⟩
   cases v with
   | none => exact ReflTransGen.refl
   | some u => exact hj.trans (w jy u)

/-- The rank-`r` whirl matroid `𝒲_r` on `Bool × Fin r` (`2r` elements, `r ≥ 3`), obtained from the
wheel matroid `W_r` by relaxing its unique rim circuit-hyperplane. -/
noncomputable def whirlMatroid (r : ℕ) (hr : 3 ≤ r) : FinMatroid (Bool × Fin r) :=
  relaxMatroid (wheelMatroid r hr) (rimEdges r)
    (rimEdges_card_eq_wheel_rank r hr) (rimEdges_circuit_hyperplane r hr)
section
variable {E : Type*} [DecidableEq E] [Fintype E]
private theorem k5 (r : ℕ) (hr : 3 ≤ r) : rimEdges r ∉ (wheelMatroid r hr).bases := by
 intro h; have hc := ((qm (wheelEnds r) _).1 h).2 none (some ⟨0, by omega⟩)
 rcases ReflTransGen.cases_head hc with h0 | ⟨w, ⟨⟨b, i⟩, hb, hend⟩, _⟩
 · cases h0
 · have q : b = false := (mem_filter.1 hb).2
   subst q; simp [wheelEnds] at hend
private theorem kb (r : ℕ) (hr : 3 ≤ r) : spokeEdges r ∈ (wheelMatroid r hr).bases := by
 refine (qm (wheelEnds r) _).2 ⟨?_, k6 none (fun v => ?_)⟩
 · rw [jd, card_option, Fintype.card_fin]
 · cases v with
   | none => exact ReflTransGen.refl
   | some i =>
    exact ReflTransGen.single ⟨(true, i), mem_filter.2 ⟨mem_univ _, rfl⟩, inl rfl⟩
private theorem gk (r : ℕ) : univ \ rimEdges r = spokeEdges r := by
 ext ⟨b, i⟩; cases b <;> simp [rimEdges, spokeEdges]
private theorem qy (r : ℕ) (hr : 3 ≤ r) : (whirlMatroid r hr).rank = r := by
 rw [whirlMatroid, pae, qa]
private theorem qe (r : ℕ) : Fintype.card (Bool × Fin r) = 2 * r := by
 rw [card_prod, card_bool, Fintype.card_fin]
private theorem qh (r : ℕ) (hr : 3 ≤ r) (B : Finset (Bool × Fin r)) :
  B ∈ (wheelMatroid r hr).bases ↔ B.card = r ∧ gConn (wheelEnds r) B := by
 change B ∈ graphicBases (wheelEnds r) ↔ _
 rw [qm, card_option, Fintype.card_fin, Nat.add_right_cancel_iff]
private theorem q8 (r : ℕ) (hr : 3 ≤ r) (B : Finset (Bool × Fin r)) :
  B ∈ (whirlMatroid r hr).bases ↔ B = rimEdges r ∨ B ∈ (wheelMatroid r hr).bases :=
 mem_insert
private def qx (r : ℕ) (hr : 1 ≤ r) : Bool × Fin r ≃ Bool × Fin r where
 toFun
  | (false, i) => (true, q7 i)
  | (true, i) => (false, i)
 invFun
  | (true, i) => (false, qw i)
  | (false, i) => (true, i)
 left_inv := fun ⟨b, i⟩ => by cases b <;> simp [kg hr]
 right_inv := fun ⟨b, i⟩ => by cases b <;> simp [zq hr]
private theorem kq (r : ℕ) (hr : 3 ≤ r) (B : Finset (Bool × Fin r)) :
  B ∈ (wheelMatroid r hr).bases →
  (univ \ B).map (qx r (by omega)).toEmbedding ∈ (wheelMatroid r hr).bases := by
 intro hB; let φ := qx r (by omega)
 let B' := (univ \ B).map φ.toEmbedding
 obtain ⟨hBc, hu⟩ := (qm (wheelEnds r) B).1 hB; rw [card_option, Fintype.card_fin] at hBc
 have u0 : B'.card = r := by
  rw [card_map, card_sdiff_of_subset (subset_univ B), card_univ, qe]; omega
 refine (qm (wheelEnds r) B').mpr ⟨by
  rw [card_option, Fintype.card_fin]; omega, ?_⟩
 have h3 : ∀ i : Fin r, (true, i) ∈ B' ↔ (false, qw i) ∉ B := by
  intro i; simp only [B', mem_map, mem_sdiff, mem_univ, true_and, coe_toEmbedding]; exact ⟨by
          rintro ⟨a, ha, he⟩
          have hae : a = (false, qw i) := by
           have := congrArg φ.symm he; rwa [φ.symm_apply_apply] at this
          rwa [hae] at ha,
        fun ha => ⟨(false, qw i), ha,
         by simp [φ, qx, zq (r := r) (by omega)]⟩⟩
 have h8 : ∀ i : Fin r, (false, i) ∈ B' ↔ (true, i) ∉ B := by
  intro i; simp only [B', mem_map, mem_sdiff, mem_univ, true_and, coe_toEmbedding]; exact ⟨by
          rintro ⟨a, ha, he⟩
          have hae : a = (true, i) := by
           have := congrArg φ.symm he; rwa [φ.symm_apply_apply] at this
          rwa [hae] at ha,
        fun ha => ⟨(true, i), ha, rfl⟩⟩
 let R : Fin r → Prop := fun i => ReflTransGen (gAdj (wheelEnds r) B') none (some i)
 have hw : ∃ i0 : Fin r, R i0 := by
  by_contra u1; apply k5 r hr
  suffices hsub : rimEdges r = B by rwa [hsub]
  refine eq_of_subset_of_card_le (fun ⟨b, i⟩ he => ?_) (by rw [qz]; omega)
  have hb : b = false := (mem_filter.1 he).2; subst hb; by_contra u6; have u2 : (true, q7 i) ∈ B' :=
   (h3 (q7 i)).2 (by rwa [kg (r := r) (by omega)])
  exact u1 ⟨q7 i, ReflTransGen.single ⟨(true, q7 i), u2, inl rfl⟩⟩
 obtain ⟨i0, hi0⟩ := hw
 suffices hall : ∀ i : Fin r, R i by
  refine k6 none (fun v => ?_)
  cases v with
  | none => exact ReflTransGen.refl
  | some i => exact hall i
 by_contra hl; let l : ℕ → Fin r := fun k => ⟨(i0.1 + k) % r, mod_lt _ (by omega)⟩
 have o : ∀ k : ℕ, q7 (l k) = l (k + 1) := fun k => by
  ext; simp [q7, l, mod_add_mod, add_assoc]
 have h7 : ∃ k : ℕ, ¬ R (l k) := by
  have : ∃ j : Fin r, ¬ R j := of_not_not (fun h => hl (fun j => of_not_not (fun hj => h ⟨j, hj⟩)))
  obtain ⟨j, hj⟩ := this; refine ⟨(j.1 + r - i0.1) % r, ?_⟩
  have heq : l ((j.1 + r - i0.1) % r) = j := by
   ext; simp only [l, add_mod_mod]
   rw [show i0.1 + (j.1 + r - i0.1) = j.1 + r from by have := i0.isLt; omega,
     add_mod_right, mod_eq_of_lt j.2]
  rwa [heq]
 have hf : DecidablePred (fun k : ℕ => ¬ R (l k)) := fun _ => Classical.dec _
 let k1 : ℕ := @Nat.find (fun k => ¬ R (l k)) hf h7
 have hk₁_spec : ¬ R (l k1) := @Nat.find_spec (fun k => ¬ R (l k)) hf h7
 have hk₁_pos : 0 < k1 := Nat.pos_of_ne_zero (fun h0 => hk₁_spec (by
  have : l k1 = i0 := by rw [h0]; ext; simp [l, mod_eq_of_lt i0.isLt]
  rwa [this]))
 have hk₁_prev : R (l (k1 - 1)) := of_not_not
  (@Nat.find_min (fun k => ¬ R (l k)) hf h7 (k1 - 1) (by omega))
 have h5 : ∃ d : ℕ, R (l (k1 + d)) := by
  refine ⟨r - k1 % r, ?_⟩
  have heq : l (k1 + (r - k1 % r)) = i0 := by
   ext; simp only [l]; have hy : r ∣ k1 + (r - k1 % r) := by
     refine ⟨k1 / r + 1, ?_⟩
     have := Nat.div_add_mod k1 r; have := mod_lt k1 (by omega : 0 < r); rw [mul_add_one]; omega
   obtain ⟨q, hq⟩ := hy; have u3 : i0.1 + (k1 + (r - k1 % r)) = i0.1 + r * q := by rw [hq]
   rw [u3, Nat.add_mul_mod_self_left, mod_eq_of_lt i0.isLt]
  rwa [heq]
 have hg : DecidablePred (fun d : ℕ => R (l (k1 + d))) := fun _ => Classical.dec _
 let d0 : ℕ := @Nat.find (fun d => R (l (k1 + d))) hg h5
 have hd₀_spec : R (l (k1 + d0)) := @Nat.find_spec (fun d => R (l (k1 + d))) hg h5
 have hd₀_pos : 0 < d0 := Nat.pos_of_ne_zero (fun h0 => hk₁_spec (by simpa [h0] using hd₀_spec))
 have hd₀_all : ∀ t < d0, ¬ R (l (k1 + t)) := fun t ht =>
  @Nat.find_min (fun d => R (l (k1 + d))) hg h5 t ht
 let w := l (k1 - 1)
 let c := l (k1 + (d0 - 1))
 have hm : w ≠ c := fun h => hd₀_all (d0 - 1) (by omega) (by change R c; rwa [← h])
 have h9 : (true, w) ∈ B := of_not_not (fun hn =>
  hk₁_spec (hk₁_prev.tail ⟨(false, w), (h8 w).2 hn, inl (by
   change (some w, some (q7 w)) = _; rw [o, show k1 - 1 + 1 = k1 from by omega])⟩))
 have ho : (true, c) ∈ B := of_not_not (fun hn =>
  hd₀_all (d0 - 1) (by omega) (hd₀_spec.tail ⟨(false, c), (h8 c).2 hn, inr (by
            change (some c, some (q7 c)) = _
            rw [o, show k1 + (d0 - 1) + 1 = k1 + d0 from by omega])⟩))
 have hp : ∀ t < d0, (false, l (k1 - 1 + t)) ∈ B := by
  intro t ht; have hh : qw (l (k1 + t)) = l (k1 - 1 + t) := by
   rw [show k1 + t = (k1 - 1 + t) + 1 from by omega, ← o, kg (r := r) (by omega)]
  exact of_not_not (fun hn => hd₀_all t ht (ReflTransGen.single
   ⟨(true, l (k1 + t)), (h3 _).2 (hh ▸ hn), inl rfl⟩))
 let Be := B.erase (true, c)
 have hv : ∀ t : ℕ, t ≤ d0 → ReflTransGen (gAdj (wheelEnds r) Be) none (some (l (k1 - 1 + t))) := by
  intro t
  induction t with
  | zero =>
   intro _; rw [Nat.add_zero]; exact ReflTransGen.single ⟨(true, w), mem_erase.2
     ⟨fun h => hm (mk.inj h).2, h9⟩, inl rfl⟩
  | succ t ih =>
   intro ht; refine (ih (by omega)).tail ⟨(false, l (k1 - 1 + t)),
     mem_erase.2 ⟨by simp, hp t (by omega)⟩, inl ?_⟩
   change (some _, some (q7 _)) = _; rw [o, show k1 - 1 + t + 1 = k1 - 1 + (t + 1) from by omega]
 have h6 : ReflTransGen (gAdj (wheelEnds r) Be) none (some c) := by
  simpa [c, show k1 - 1 + d0 = k1 + (d0 - 1) from by omega] using hv d0 le_rfl
 have hi : gConn (wheelEnds r) Be := fun p q => by
  have u4 := hu p q
  induction u4 with
  | refl => exact ReflTransGen.refl
  | tail _ hrs ihr =>
   obtain ⟨e, he, her⟩ := hrs; by_cases hz : e = (true, c)
   · subst hz; simp only [wheelEnds] at her
     rcases her with h | h
     · have h1 := (mk.inj h).1; have h2 := (mk.inj h).2
       rw [← h1] at ihr; rw [← h2]; exact ihr.trans h6
     · have h1 := (mk.inj h).1; have h2 := (mk.inj h).2
       rw [← h2] at ihr; rw [← h1]; exact ihr.trans (kt h6)
   · exact ihr.tail ⟨e, mem_erase.2 ⟨hz, he⟩, her⟩
 have u5 := f5 (wheelEnds r) Be hi; have u7 : Be.card + 1 = B.card := card_erase_add_one ho
 rw [card_option, Fintype.card_fin] at u5; omega
private theorem gg (r : ℕ) (hr : 3 ≤ r) (B : Finset (Bool × Fin r)) :
   univ \ B ∈ (wheelMatroid r hr).bases ↔
    B.map (qx r (by omega)).toEmbedding ∈ (wheelMatroid r hr).bases := by
 let φ := qx r (by omega)
 refine ⟨fun h => by
  simpa [Finset.sdiff_sdiff_eq_self (subset_univ B)] using kq r hr _ h, fun h => ?_⟩
 have h1 := kq r hr _ h; rw [← gq φ B] at h1; obtain ⟨hc, hco⟩ := (qm (wheelEnds r) _).1 h1
 rw [card_map, card_map] at hc; refine (qm (wheelEnds r) _).2 ⟨hc, k6 none fun v => ?_⟩
 let vs : Option (Fin r) → Option (Fin r) | none => none | some i => some (qw i)
 have w : ∀ p q, ReflTransGen (gAdj (wheelEnds r)
    (((univ \ B).map φ.toEmbedding).map φ.toEmbedding)) p q →
    ReflTransGen (gAdj (wheelEnds r) (univ \ B)) (vs p) (vs q) := fun p q t => by
   induction t with
   | refl => exact .refl
   | tail _ hs ih =>
    obtain ⟨_, m1, hp⟩ := hs; obtain ⟨_, m2, rfl⟩ := mem_map.1 m1
    obtain ⟨⟨b, i⟩, hbi, rfl⟩ := mem_map.1 m2
    have he : wheelEnds r (b, i) = (vs (wheelEnds r (φ (φ (b, i)))).1,
       vs (wheelEnds r (φ (φ (b, i)))).2) := by
     cases b
     · exact Prod.ext (congrArg some (kg (r := r) (by omega) i).symm)
        (congrArg some (kg (r := r) (by omega) (q7 i)).symm)
     · simp [vs, φ, qx, wheelEnds, kg (r := r) (by omega)]
    refine ih.tail ⟨(b, i), hbi, ?_⟩
    rcases hp with h2 | h2 <;> rw [← (mk.inj h2).1, ← (mk.inj h2).2]
    exacts [inl he, inr he]
 cases v with
 | none => exact .refl
 | some i =>
   have h := w none (some (q7 i)) (hco _ _); simpa [vs, kg (r := r) (by omega)] using h
private theorem cm (r : ℕ) (hr : 3 ≤ r) :
  IsMatroidIso (wheelMatroid r hr).dual (wheelMatroid r hr) :=
 ⟨qx r (by omega), fun B => by rw [q9, gg r hr]⟩
private theorem fh (r : ℕ) (hr : 3 ≤ r) :
  IsMatroidIso (whirlMatroid r hr).dual (whirlMatroid r hr) := by
 let ψ := qx r (by omega)
 have w : (spokeEdges r).map ψ.toEmbedding = rimEdges r := by
  ext ⟨b, i⟩; cases b <;> simp [spokeEdges, rimEdges, ψ, qx]
 refine ⟨ψ, fun B => ?_⟩
 rw [q9, q8, q8, gg]; exact or_congr_left ⟨fun h => by
  rw [← Finset.sdiff_sdiff_eq_self (subset_univ B), h, gk, w],
  fun h => by
   rw [map_injective ψ.toEmbedding (h.trans w.symm), ← gk,
    Finset.sdiff_sdiff_eq_self (subset_univ _)]⟩
private def qv (r : ℕ) (hr : 3 ≤ r) : Bool × Fin r ≃ Bool × Fin r :=
 let vmap : Fin r → Fin r := fun i => ⟨(r + 1 - i.1) % r, mod_lt _ (by omega)⟩
 let emap : Fin r → Fin r := fun i => ⟨(r - i.1) % r, mod_lt _ (by omega)⟩
 have hv : Involutive vmap := fun i => by
  ext; simp only [vmap]; by_cases h0 : i.1 = 0
  · simp [h0, show (r + 1) % r = 1 from by
      rw [show r + 1 = 1 + r from by omega, add_mod_right, mod_eq_of_lt (by omega)]]
  · by_cases h1 : i.1 = 1
    · simp [h1, show (r + 1) % r = 1 from by
       rw [show r + 1 = 1 + r from by omega, add_mod_right, mod_eq_of_lt (by omega)]]
    · have hlt : r + 1 - i.1 < r := by have := i.isLt; omega
      rw [mod_eq_of_lt hlt, show r + 1 - (r + 1 - i.1) = i.1 from by have := i.isLt; omega,
       mod_eq_of_lt i.2]
 have he : Involutive emap := fun i => by
  ext; simp only [emap]; by_cases h0 : i.1 = 0
  · simp [h0]
  · have hlt := i.isLt
    rw [mod_eq_of_lt (by omega : r - i.1 < r), show r - (r - i.1) = i.1 from by omega,
      mod_eq_of_lt hlt]
 {
  toFun := fun p => match p with | (false, i) => (false, emap i) | (true, i) => (true, vmap i)
  invFun := fun p => match p with | (false, i) => (false, emap i) | (true, i) => (true, vmap i)
  left_inv := fun ⟨b, i⟩ => by cases b <;> simp [he i, hv i]
  right_inv := fun ⟨b, i⟩ => by cases b <;> simp [he i, hv i] }
private theorem jj (r : ℕ) (hr : 3 ≤ r) (B : Finset (Bool × Fin r)) :
  B ∈ (wheelMatroid r hr).bases ↔
  B.map (qv r hr).toEmbedding ∈ (wheelMatroid r hr).bases := by
 let ρ := qv r hr
 have c : ∀ A : Finset (Bool × Fin r), A ∈ (wheelMatroid r hr).bases →
   A.map ρ.toEmbedding ∈ (wheelMatroid r hr).bases := by
  intro A hA; obtain ⟨hAc, t⟩ := (qm (wheelEnds r) A).1 hA
  refine (qm (wheelEnds r) _).2 ⟨by rwa [card_map], ?_⟩
  let vr : Option (Fin r) → Option (Fin r)
   | none => none
   | some i => some ⟨(r + 1 - i.1) % r, mod_lt _ (by omega)⟩
  have w : Involutive vr := fun v => by
   cases v with
   | none => rfl
   | some i =>
     have := (qv r hr).left_inv (true, i); simpa [qv, vr] using (mk.inj this).2
  have o : ∀ p q, gAdj (wheelEnds r) A p q →
     gAdj (wheelEnds r) (A.map ρ.toEmbedding) (vr p) (vr q) := by
   intro p q ⟨⟨b, i⟩, h6, h7⟩; refine ⟨ρ (b, i), mem_map_of_mem ρ.toEmbedding h6, ?_⟩
   have l : wheelEnds r (ρ (b, i)) = (vr (wheelEnds r (b, i)).1, vr (wheelEnds r (b, i)).2) ∨
       wheelEnds r (ρ (b, i)) = (vr (wheelEnds r (b, i)).2, vr (wheelEnds r (b, i)).1) := by
     cases b
     · right; simp only [ρ, qv, wheelEnds, vr]
       refine Prod.ext (congrArg some (Fin.ext ?_)) (congrArg some (Fin.ext ?_))
       · dsimp only [q7]
         have hlt := i.isLt; by_cases h0 : i.1 = 0
         · rw [h0]; simp [mod_eq_of_lt (by omega : 1 < r)]
         · by_cases hl : i.1 + 1 = r
           · rw [hl, mod_self, Nat.sub_zero, show r + 1 = 1 + r from by omega, add_mod_right,
              show r - i.1 = 1 from by omega]
           · rw [mod_eq_of_lt (by omega : i.1 + 1 < r),
              show r + 1 - (i.1 + 1) = r - i.1 from by omega]
       · dsimp only [q7]
         have hlt := i.isLt; by_cases h0 : i.1 = 0
         · rw [h0, Nat.sub_zero, mod_self, zero_add,
             show r + 1 - 0 = 1 + r from by omega, add_mod_right]
         · rw [mod_eq_of_lt (by omega : r - i.1 < r), show r - i.1 + 1 = r + 1 - i.1 from by omega]
     · left; rfl
   rcases h7 with h | h
   · rw [← (mk.inj h).1, ← (mk.inj h).2]; exact l
   · rw [← (mk.inj h).1, ← (mk.inj h).2]; exact l.symm
  intro u v; have h5 := t (vr u) (vr v); have h1 : ∀ p q, ReflTransGen (gAdj (wheelEnds r) A) p q →
     ReflTransGen (gAdj (wheelEnds r) (A.map ρ.toEmbedding)) (vr p) (vr q) := by
   intro p q h8; induction h8 with
   | refl => exact ReflTransGen.refl
   | tail _ hrs ihr => exact ihr.tail (o _ _ hrs)
  simpa [w u, w v] using h1 _ _ h5
 refine ⟨c B, fun h => ?_⟩
 have h2 := c _ h; have h3 : (B.map ρ.toEmbedding).map ρ.toEmbedding = B := by
  ext z; simp only [mem_map, coe_toEmbedding]
  exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, he⟩; have h0 : ρ (ρ a) = a := ρ.left_inv a; rwa [← he, h0],
        fun hz => ⟨ρ z, ⟨z, hz, rfl⟩, ρ.left_inv z⟩⟩
 rwa [h3] at h2
private theorem jk (r : ℕ) (hr : 3 ≤ r) (B : Finset (Bool × Fin r)) :
  B ∈ (whirlMatroid r hr).bases ↔
  B.map (qv r hr).toEmbedding ∈ (whirlMatroid r hr).bases := by
 let ρ := qv r hr
 have q : ∀ A : Finset (Bool × Fin r), A = rimEdges r ↔ A.map ρ.toEmbedding = rimEdges r := by
  intro A; have w : (rimEdges r).map ρ.toEmbedding = rimEdges r := by
   ext ⟨b, i⟩; simp only [mem_map, coe_toEmbedding, rimEdges, mem_filter, mem_univ, true_and]
   cases b
   · exact ⟨fun _ => rfl, fun _ => ⟨ρ (false, i), rfl, ρ.left_inv (false, i)⟩⟩
   · refine ⟨?_, fun h => by cases h⟩
     rintro ⟨⟨c, j⟩, hc, heq⟩; dsimp only at hc; subst hc; simp [ρ, qv] at heq
  exact ⟨fun h => h ▸ w, fun h => map_injective ρ.toEmbedding (h.trans w.symm)⟩
 rw [q8, q8, q, jj]
private def z9 (r : ℕ) (i : Fin r) : Finset (Bool × Fin r) := {(true, i), (false, i), (true, q7 i)}
private def qo (r : ℕ) (i : Fin r) : Finset (Bool × Fin r) := {(false, qw i), (true, i), (false, i)}
private theorem ji (r : ℕ) (hr : 2 ≤ r) (i : Fin r) : (z9 r i).card = 3 := by
 rw [z9, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
 · simp
 · simp [(k7 hr i).symm]
private theorem fg (r : ℕ) (hr : 2 ≤ r) (i : Fin r) : (qo r i).card = 3 := by
 rw [qo, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
 · simp
 · simp [jr hr i]
private theorem ck (r : ℕ) (hr : 3 ≤ r) (e1 e2 : Bool × Fin r) :
   (wheelMatroid r hr).IsIndep {e1, e2} := by
 rcases e1 with ⟨b1, i1⟩; rcases e2 with ⟨b2, i2⟩
 cases b1 <;> cases b2
 · have q : ∃ i3 : Fin r, i3 ≠ i1 ∧ i3 ≠ i2 := by
     by_contra t; have w : (univ : Finset (Fin r)) ⊆ {i1, i2} := fun k _ => by
      by_cases h1 : k = i1
      · simp [h1]
      · have h2 : k = i2 := of_not_not (fun h2 => t ⟨k, h1, h2⟩)
        simp [h2]
     have := (card_le_card w).trans (card_insert_le i1 {i2})
     rw [card_univ, Fintype.card_fin, card_singleton] at this; omega
   obtain ⟨i3, h31, h32⟩ := q; refine ⟨insert (true, i1) ((rimEdges r).erase (false, i3)),
     rimEdges_circuit_hyperplane r hr (false, i3)
      (mem_filter.2 ⟨mem_univ _, rfl⟩) (true, i1) (by simp [rimEdges]), ?_⟩
   intro z hz; rcases mem_insert.1 hz with rfl | hz'
   · exact mem_insert_of_mem (mem_erase.2
      ⟨fun h => h31 (mk.inj h).2.symm, mem_filter.2 ⟨mem_univ _, rfl⟩⟩)
   · rw [mem_singleton.1 hz']
     exact mem_insert_of_mem (mem_erase.2
      ⟨fun h => h32 (mk.inj h).2.symm, mem_filter.2 ⟨mem_univ _, rfl⟩⟩)
 · refine ⟨insert (true, i2) ((rimEdges r).erase (false, q7 i1)),
     rimEdges_circuit_hyperplane r hr _ (mem_filter.2 ⟨mem_univ _, rfl⟩)
      (true, i2) (by simp [rimEdges]), ?_⟩
   intro z hz; rcases mem_insert.1 hz with rfl | hz'
   · exact mem_insert_of_mem (mem_erase.2 ⟨fun h => k7 (by omega) i1 (mk.inj h).2.symm,
       mem_filter.2 ⟨mem_univ _, rfl⟩⟩)
   · rw [mem_singleton.1 hz']; exact mem_insert_self _ _
 · refine ⟨insert (true, i1) ((rimEdges r).erase (false, q7 i2)),
     rimEdges_circuit_hyperplane r hr _ (mem_filter.2 ⟨mem_univ _, rfl⟩)
      (true, i1) (by simp [rimEdges]), ?_⟩
   intro z hz; rcases mem_insert.1 hz with rfl | hz'
   · exact mem_insert_self _ _
   · rw [mem_singleton.1 hz']
     exact mem_insert_of_mem (mem_erase.2 ⟨fun h => k7 (by omega) i2 (mk.inj h).2.symm,
       mem_filter.2 ⟨mem_univ _, rfl⟩⟩)
 · refine ⟨spokeEdges r, kb r hr, fun z hz => ?_⟩
   rcases mem_insert.1 hz with rfl | hz'
   · exact mem_filter.2 ⟨mem_univ _, rfl⟩
   · rw [mem_singleton.1 hz']; exact mem_filter.2 ⟨mem_univ _, rfl⟩
private theorem zl (r : ℕ) (hr : 3 ≤ r) : (wheelMatroid r hr).IsSimple := by
 intro C hC; by_contra h2; have o := ky _ hC; obtain ⟨e1, he1⟩ := o
 have t : C ⊆ {e1} ∨ ∃ e2, C ⊆ {e1, e2} := by
   by_cases h1 : C ⊆ {e1}
   · exact inl h1
   · right
     obtain ⟨e2, he2, hne2⟩ : ∃ e2 ∈ C, e2 ≠ e1 := of_not_not (fun h =>
      h1 (fun z hz => mem_singleton.2 (of_not_not (fun h0 => h ⟨z, hz, h0⟩))))
     refine ⟨e2, fun z hz => ?_⟩
     by_contra c; have h3 : 3 ≤ C.card := by
      have q : ({e1, e2, z} : Finset _) ⊆ C := by
       intro w hw; simp only [mem_insert, mem_singleton] at hw
       rcases hw with rfl | rfl | rfl <;> assumption
      have l : ({e1, e2, z} : Finset _).card = 3 := by
       rw [card_insert_of_notMem (by
         simp only [mem_insert, mem_singleton, not_or]
         exact ⟨hne2.symm, fun h => c (h ▸ mem_insert_self _ _)⟩),
        card_insert_of_notMem (by
         simp only [mem_singleton]
         exact fun h => c (h ▸ mem_insert_of_mem (mem_singleton_self _))),
        card_singleton]
      exact l ▸ card_le_card q
     omega
 rcases t with hs | ⟨e2, hs⟩
 · exact hC.1 (zm _ (ck r hr e1 e1) (by simpa using hs))
 · exact hC.1 (zm _ (ck r hr e1 e2) hs)
private theorem jc {E1 E2 : Type*} [DecidableEq E1] [Fintype E1]
  [DecidableEq E2] [Fintype E2] {M1 : FinMatroid E1} {M2 : FinMatroid E2}
  (t : IsMatroidIso M1 M2) (hs : M2.IsSimple) : M1.IsSimple := by
 obtain ⟨φ, hφ⟩ := t
 have q : ∀ I : Finset E1, M1.IsIndep I ↔ M2.IsIndep (I.map φ.toEmbedding) := fun I =>
  ⟨fun ⟨B, hB, hIB⟩ => ⟨B.map φ.toEmbedding, (hφ B).1 hB, map_subset_map.2 hIB⟩,
   fun ⟨B, hB, hIB⟩ => ⟨B.map φ.symm.toEmbedding, (hφ _).2 (by
     convert hB using 1; ext z; simp),
     fun z hz => mem_map.2 ⟨φ z, hIB (mem_map_of_mem φ.toEmbedding hz), φ.symm_apply_apply z⟩⟩⟩
 intro C hC; have hC' : M2.IsCircuit (C.map φ.toEmbedding) := by
  refine ⟨fun h => hC.1 ((q C).2 h), fun w hw => ?_⟩
  obtain ⟨u, hu, rfl⟩ := mem_map.1 hw
  have c : (C.map φ.toEmbedding).erase (φ.toEmbedding u) = (C.erase u).map φ.toEmbedding := by
    ext v; simp [mem_erase]
  rw [c]; exact (q _).1 (hC.2 u hu)
 simpa using hs _ hC'
private theorem ca {E1 E2 : Type*} [DecidableEq E1] [Fintype E1]
  [DecidableEq E2] [Fintype E2] {M1 : FinMatroid E1} {M2 : FinMatroid E2}
  (hiso : IsMatroidIso M1 M2) (hcs : M2.IsCosimple) : M1.IsCosimple :=
 jc (cb hiso) hcs
private theorem ka (r : ℕ) (hr : 3 ≤ r) : (wheelMatroid r hr).IsCosimple := jc (cm r hr) (zl r hr)
private theorem jp (r : ℕ) (hr : 3 ≤ r) : (whirlMatroid r hr).IsSimple := by
 intro C hC; by_contra c
 have q : ∀ I, (wheelMatroid r hr).IsIndep I → (whirlMatroid r hr).IsIndep I :=
  fun I ⟨B, hB, o⟩ => ⟨B, mem_insert_of_mem hB, o⟩
 have hW : (wheelMatroid r hr).IsCircuit C := by
  refine ⟨fun h => hC.1 (q C h), fun x hx => ?_⟩
  obtain ⟨B, hB, hxB⟩ := hC.2 x hx; rcases mem_insert.1 hB with rfl | hBm
  · obtain ⟨z, hz⟩ := zn (s := C.erase x) (t := rimEdges r)
     (by rw [qz]; have := card_erase_le (s := C) (a := x); omega)
    exact ⟨insert (true, ⟨0, by omega⟩) ((rimEdges r).erase z),
     rimEdges_circuit_hyperplane r hr z (mem_sdiff.1 hz).1 _ (by simp [rimEdges]),
     fun w hw => mem_insert_of_mem (mem_erase.2 ⟨fun h => (mem_sdiff.1 hz).2 (h ▸ hw), hxB hw⟩)⟩
  · exact ⟨B, hBm, hxB⟩
 exact c (zl r hr C hW)
private theorem gz (r : ℕ) (hr : 3 ≤ r) : (whirlMatroid r hr).IsCosimple := jc (fh r hr) (jp r hr)
private theorem k9 (r : ℕ) (hr : 3 ≤ r) (i : Fin r) : ¬ (wheelMatroid r hr).IsIndep (z9 r i) := by
 rintro ⟨B, hB, hsub⟩
 obtain ⟨hBc, q⟩ := (qm (wheelEnds r) B).1 hB; have h1 : (true, i) ∈ B := hsub (by simp [z9])
 have h2 : (false, i) ∈ B := hsub (by simp [z9])
 have h3 : (true, q7 i) ∈ B := hsub (by simp [z9])
 let Be := B.erase (false, i)
 have w : ReflTransGen (gAdj (wheelEnds r) Be) (some i) (some (q7 i)) :=
  (ReflTransGen.single ⟨(true, i), mem_erase.2 ⟨by simp, h1⟩, inr rfl⟩).trans (ReflTransGen.single
     ⟨(true, q7 i), mem_erase.2 ⟨by simp, h3⟩, inl rfl⟩)
 have hconn' : gConn (wheelEnds r) Be := fun u v => by
  have c := q u v
  induction c with
  | refl => exact ReflTransGen.refl
  | tail _ hpq ih =>
   obtain ⟨e, he, hep⟩ := hpq; by_cases t : e = (false, i)
   · subst t
     change (some i, some (q7 i)) = _ ∨ (some i, some (q7 i)) = _ at hep; rcases hep with h | h
     · obtain ⟨h1', h2'⟩ := mk.inj h; rw [← h2']; rw [← h1'] at ih; exact ih.trans w
     · obtain ⟨h1', h2'⟩ := mk.inj h; rw [← h1']; rw [← h2'] at ih
       exact ih.trans (kt w)
   · exact ih.tail ⟨e, mem_erase.2 ⟨t, he⟩, hep⟩
 have o := f5 (wheelEnds r) Be hconn'; have l : Be.card + 1 = B.card := card_erase_add_one h2
 rw [card_option, Fintype.card_fin] at o hBc; omega
private theorem qq {M : FinMatroid E} (hs : M.IsSimple) {C : Finset E} (hcard : C.card = 3)
  (w : ¬ M.IsIndep C) : M.IsCircuit C := by
 refine ⟨w, fun x hx => ?_⟩
 by_contra hd; obtain ⟨K, hKC, hKc⟩ := zg M hd; have h1 := hs K hKc; have h2 := card_le_card hKC
 have h3 := card_erase_add_one hx; omega
private theorem zo (r : ℕ) (hr : 3 ≤ r) (C : Finset (Bool × Fin r)) :
   (C.card = 3 ∧ (wheelMatroid r hr).IsCircuit C) ↔
   (∃ i : Fin r, C = z9 r i) ∨ (r = 3 ∧ C = rimEdges r) := by
 constructor
 · rintro ⟨hc3, hC⟩
   let sp := C.filter (fun e => e.1 = true)
   let rm := C.filter (fun e => e.1 = false)
   have hf : sp.card + rm.card = 3 := by
     have := card_filter_add_card_filter_not (s := C) (fun e => e.1 = true)
     have h8 : C.filter (fun e => ¬ (e.1 = true)) = rm := by ext ⟨b, i⟩; cases b <;> simp [rm]
     rw [h8] at this; exact this.trans hc3
   have h7 : sp.card ≠ 3 := fun h3 => by
     have heq : sp = C := eq_of_subset_of_card_le (filter_subset _ C) (by omega)
     exact hC.1 ⟨spokeEdges r, kb r hr, fun e he =>
       mem_filter.2 ⟨mem_univ e, (mem_filter.1 (by rwa [heq] : e ∈ sp)).2⟩⟩
   by_cases h9 : sp.card = 0
   · have hsub : C ⊆ rimEdges r := fun ⟨b, i⟩ he => by
       cases b
       · exact mem_filter.2 ⟨mem_univ _, rfl⟩
       · have h0 : (true, i) ∈ sp := mem_filter.2 ⟨he, rfl⟩
         rw [card_eq_zero.1 h9] at h0; exact absurd h0 (notMem_empty _)
     by_cases hl : r = 3
     · exact inr ⟨hl, eq_of_subset_of_card_le hsub (by rw [qz]; omega)⟩
     · exfalso
       obtain ⟨z, hz⟩ := zn (s := C) (t := rimEdges r) (by rw [qz]; omega)
       exact hC.1 ⟨insert (true, ⟨0, by omega⟩) ((rimEdges r).erase z),
         rimEdges_circuit_hyperplane r hr z (mem_sdiff.1 hz).1 _ (by simp [rimEdges]),
         fun w hw => mem_insert_of_mem (mem_erase.2
           ⟨fun h => (mem_sdiff.1 hz).2 (h ▸ hw), hsub hw⟩)⟩
   · by_cases ha : sp.card = 1
     · exfalso
       obtain ⟨s, h6⟩ := card_eq_one.1 ha
       have hm : s.1 = true := (mem_filter.1 (by rw [h6]; exact mem_singleton_self s : s ∈ sp)).2
       have q : rm ⊆ rimEdges r := fun e he => mem_filter.2 ⟨mem_univ e, (mem_filter.1 he).2⟩
       obtain ⟨z, hz⟩ := zn (s := rm) (t := rimEdges r) (by rw [qz]; omega)
       exact hC.1 ⟨insert s ((rimEdges r).erase z),
         rimEdges_circuit_hyperplane r hr z (mem_sdiff.1 hz).1 s (by simp [rimEdges, hm]),
         fun ⟨b, i⟩ he => by
           cases b
           · have hg : (false, i) ∈ rm := mem_filter.2 ⟨he, rfl⟩
             exact mem_insert_of_mem (mem_erase.2 ⟨fun h => (mem_sdiff.1 hz).2 (h ▸ hg), q hg⟩)
           · have : (true, i) = s := mem_singleton.1 (h6 ▸ mem_filter.2 ⟨he, rfl⟩)
             exact this ▸ mem_insert_self _ _⟩
     · left
       have ho : sp.card = 2 := by omega
       have hb : rm.card = 1 := by omega
       obtain ⟨e0, he0⟩ := card_eq_one.1 hb; have he0m := mem_filter.1 (he0 ▸ mem_singleton_self e0)
       rcases e0 with ⟨be, k⟩; cases he0m.2
       by_cases hsub : z9 r k ⊆ C
       · exact ⟨k, (eq_of_subset_of_card_le hsub (by rw [hc3, ji r (by omega)])).symm⟩
       · exfalso; apply hC.1
         have h5 : (true, k) ∉ C ∨ (true, q7 k) ∉ C := by
           by_contra o; apply hsub; intro z hz; simp only [z9, mem_insert, mem_singleton] at hz
           rcases hz with rfl | rfl | rfl
           · exact of_not_not (fun h => o (inl h))
           · exact he0m.1
           · exact of_not_not (fun h => o (inr h))
         have l : ∀ u : Fin r, (u = k ∨ u = q7 k) → (true, u) ∉ C →
             (wheelMatroid r hr).IsIndep C := by
           intro u hu hp; let B := insert (false, k) ((spokeEdges r).erase (true, u))
           have hB : B ∈ (wheelMatroid r hr).bases := by
             refine (qm (wheelEnds r) B).2 ⟨?_, k6 none (fun v => ?_)⟩
             · have hn : (false, k) ∉ (spokeEdges r).erase (true, u) := by simp [spokeEdges]
               have c : (true, u) ∈ spokeEdges r := mem_filter.2 ⟨mem_univ _, rfl⟩
               rw [card_insert_of_notMem hn, card_erase_of_mem c,
                jd, card_option, Fintype.card_fin]; omega
             · cases v with
               | none => exact ReflTransGen.refl
               | some j =>
                by_cases hh : j = u
                · subst hh
                  have hi := (k7 (by omega) k).symm
                  rcases hu with rfl | rfl
                  · exact (ReflTransGen.single ⟨(true, q7 j), mem_insert_of_mem (mem_erase.2
                       ⟨fun h => hi (mk.inj h).2.symm,
                        mem_filter.2 ⟨mem_univ _, rfl⟩⟩), inl rfl⟩).tail
                     ⟨(false, j), mem_insert_self _ _, inr rfl⟩
                  · exact (ReflTransGen.single ⟨(true, k), mem_insert_of_mem (mem_erase.2
                       ⟨fun h => hi (mk.inj h).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩), inl rfl⟩).tail
                     ⟨(false, k), mem_insert_self _ _, inl rfl⟩
                · exact ReflTransGen.single ⟨(true, j), mem_insert_of_mem (mem_erase.2
                     ⟨fun h => hh (mk.inj h).2, mem_filter.2 ⟨mem_univ _, rfl⟩⟩), inl rfl⟩
           refine ⟨B, hB, fun ⟨b, j⟩ hj => ?_⟩
           cases b
           · have : (false, j) = (false, k) := mem_singleton.1 (he0 ▸ mem_filter.2 ⟨hj, rfl⟩)
             exact this ▸ mem_insert_self _ _
           · exact mem_insert_of_mem (mem_erase.2
               ⟨fun h => hp (h ▸ hj), mem_filter.2 ⟨mem_univ _, rfl⟩⟩)
         rcases h5 with h1 | h2
         · exact l k (inl rfl) h1
         · exact l (q7 k) (inr rfl) h2
 · rintro (⟨i, rfl⟩ | ⟨rfl, rfl⟩)
   · exact ⟨ji r (by omega) i, qq (zl r hr) (ji r (by omega) i) (k9 r hr i)⟩
   · refine ⟨qz 3, qq (zl 3 hr) (qz 3) ?_⟩
     rintro ⟨B, hB, hsub⟩
     have heq := eq_of_subset_of_card_le hsub (by rw [q4 _ hB, qa, qz])
     exact k5 3 hr (heq ▸ hB)
private theorem zf (r : ℕ) (hr : 3 ≤ r) (C : Finset (Bool × Fin r)) :
   (C.card = 3 ∧ (whirlMatroid r hr).IsCircuit C) ↔ ∃ i : Fin r, C = z9 r i := by
 have w : ∀ i : Fin r, ¬ (whirlMatroid r hr).IsIndep (z9 r i) := by
   intro i ⟨B, hB, hsub⟩; rcases mem_insert.1 hB with rfl | hBm
   · have : (true, i) ∈ rimEdges r := hsub (by simp [z9])
     simp [rimEdges] at this
   · exact k9 r hr i ⟨B, hBm, hsub⟩
 constructor
 · rintro ⟨hc3, hC⟩
   have hW : (wheelMatroid r hr).IsCircuit C := qq (zl r hr) hc3
      (fun ⟨B, hB, hsub⟩ => hC.1 ⟨B, mem_insert_of_mem hB, hsub⟩)
   rcases (zo r hr C).1 ⟨hc3, hW⟩ with h | ⟨rfl, rfl⟩
   · exact h
   · exact absurd ⟨rimEdges 3, mem_insert_self _ _, Subset.rfl⟩ hC.1
 · rintro ⟨i, rfl⟩
   exact ⟨ji r (by omega) i, qq (jp r hr) (ji r (by omega) i) (w i)⟩
private theorem j6 (r : ℕ) (hr : 1 ≤ r) (i : Fin r) :
   (qo r i).map (qx r hr).toEmbedding = z9 r i := by
 ext ⟨b, j⟩; simp only [qo, z9, mem_map, coe_toEmbedding, mem_insert, mem_singleton]; constructor
 · rintro ⟨a, ha, he⟩; rw [← he]; rcases ha with rfl | rfl | rfl
   · simp [qx, zq hr]
   · simp [qx]
   · simp [qx]
 · rintro (h | h | h) <;> cases h
   · exact ⟨(false, qw i), inl rfl, by simp [qx, zq hr]⟩
   · exact ⟨(true, i), inr (inl rfl), rfl⟩
   · exact ⟨(false, i), inr (inr rfl), rfl⟩
private theorem k3 {E1 E2 : Type*} [DecidableEq E1] [Fintype E1]
   [DecidableEq E2] [Fintype E2] {M1 : FinMatroid E1} {M2 : FinMatroid E2}
   (φ : E1 ≃ E2) (hφ : ∀ B, B ∈ M1.bases ↔ B.map φ.toEmbedding ∈ M2.bases) (C : Finset E1) :
   M1.IsCircuit C ↔ M2.IsCircuit (C.map φ.toEmbedding) := by
 have q : ∀ I : Finset E1, M1.IsIndep I ↔ M2.IsIndep (I.map φ.toEmbedding) := fun I =>
   ⟨fun ⟨B, hB, hIB⟩ => ⟨B.map φ.toEmbedding, (hφ B).1 hB, map_subset_map.2 hIB⟩,
    fun ⟨B, hB, hIB⟩ => ⟨B.map φ.symm.toEmbedding, (hφ _).2 (by convert hB using 1; ext z; simp),
      fun z hz => mem_map.2 ⟨φ z, hIB (mem_map_of_mem φ.toEmbedding hz), φ.symm_apply_apply z⟩⟩⟩
 refine ⟨fun hC => ⟨fun h => hC.1 ((q C).2 h), fun w hw => ?_⟩,
        fun hC => ⟨fun h => hC.1 ((q C).1 h), fun u hu => ?_⟩⟩
 · obtain ⟨u, hu, rfl⟩ := mem_map.1 hw
   have heq : (C.map φ.toEmbedding).erase (φ.toEmbedding u) = (C.erase u).map φ.toEmbedding := by
     ext v; simp [mem_erase]
   rw [heq]; exact (q _).1 (hC.2 u hu)
 · have heq : (C.erase u).map φ.toEmbedding = (C.map φ.toEmbedding).erase (φ u) := by
     ext v; simp [mem_erase]
   exact (q _).2 (heq ▸ hC.2 (φ u) (mem_map_of_mem φ.toEmbedding hu))
private theorem ja (r : ℕ) (hr : 3 ≤ r) (K : Finset (Bool × Fin r)) :
   (K.card = 3 ∧ (wheelMatroid r hr).IsCocircuit K) ↔
   (∃ i : Fin r, K = qo r i) ∨ (r = 3 ∧ K = spokeEdges r) := by
 let ψ := qx r (by omega)
 have hψ : ∀ B, B ∈ (wheelMatroid r hr).dual.bases ↔
     B.map ψ.toEmbedding ∈ (wheelMatroid r hr).bases := by
   intro B; rw [q9]; constructor
   · intro h
     have h1 := kq r hr (univ \ B) h; have hcc : univ \ (univ \ B) = B := by ext z; simp
     rwa [hcc] at h1
   · intro h
     have h1 := (fh r hr); let f : Finset (Bool × Fin r) → Finset (Bool × Fin r) :=
      fun A => (univ \ A).map ψ.toEmbedding
     have w : Injective f := fun A1 A2 o => by
      have h' := map_injective ψ.toEmbedding o
      ext z; have hz := Finset.ext_iff.1 h' z; simp only [mem_sdiff, mem_univ, true_and] at hz
      exact Decidable.not_iff_not.1 hz
     have q : Set.MapsTo f (wheelMatroid r hr).bases (wheelMatroid r hr).bases :=
      fun A hA => kq r hr A hA
     have t : Set.SurjOn f (wheelMatroid r hr).bases (wheelMatroid r hr).bases := by
      intro Y hY; have c : ((wheelMatroid r hr).bases.image f) = (wheelMatroid r hr).bases :=
       eq_of_subset_of_card_le (fun Z hZ => by obtain ⟨A, hA, rfl⟩ := mem_image.1 hZ; exact q hA)
        (by rw [card_image_of_injective _ w])
      obtain ⟨A, hA, rfl⟩ := mem_image.1 (c.symm ▸ hY); exact ⟨A, hA, rfl⟩
     have _ := h1; obtain ⟨A, hA, hfA⟩ := t h; have hcc : univ \ (univ \ B) = B := by ext z; simp
     have o : A = univ \ B := w (by simp [f, hfA, hcc])
     exact o ▸ hA
 have l : (spokeEdges r).map ψ.toEmbedding = rimEdges r := by
   ext ⟨b, i⟩; cases b <;> simp [spokeEdges, rimEdges, ψ, qx]
 change (K.card = 3 ∧ (wheelMatroid r hr).dual.IsCircuit K) ↔ _
 rw [k3 ψ hψ K, ← card_map ψ.toEmbedding, zo r hr]
 refine or_congr ⟨?_, ?_⟩ (and_congr_right (fun _ => ⟨?_, ?_⟩))
 · rintro ⟨i, hi⟩
   exact ⟨i, map_injective ψ.toEmbedding (hi.trans (j6 r (by omega) i).symm)⟩
 · rintro ⟨i, rfl⟩; exact ⟨i, j6 r (by omega) i⟩
 · intro h; exact map_injective ψ.toEmbedding (h.trans l.symm)
 · rintro rfl; exact l
private theorem km (r : ℕ) (hr : 3 ≤ r) (K : Finset (Bool × Fin r)) :
  (K.card = 3 ∧ (whirlMatroid r hr).IsCocircuit K) ↔ ∃ i : Fin r, K = qo r i := by
 let ψ := qx r (by omega)
 let f : Finset (Bool × Fin r) → Finset (Bool × Fin r) := fun A => (univ \ A).map ψ.toEmbedding
 have q : Injective f := fun A1 A2 l => by
  have h' := map_injective ψ.toEmbedding l
  ext z; have hz := Finset.ext_iff.1 h' z; simp only [mem_sdiff, mem_univ, true_and] at hz
  exact Decidable.not_iff_not.1 hz
 have w : Set.MapsTo f (whirlMatroid r hr).bases (whirlMatroid r hr).bases := by
  intro A hA; rcases (q8 r hr A).1 hA with rfl | hAw
  · refine (q8 r hr _).2 (inl ?_)
    simp only [f, gk]
    ext ⟨b, i⟩; cases b <;> simp [spokeEdges, rimEdges, ψ, qx]
  · exact (q8 r hr _).2 (inr (kq r hr A hAw))
 have t : (whirlMatroid r hr).bases.image f = (whirlMatroid r hr).bases := eq_of_subset_of_card_le
    (fun Z hZ => by obtain ⟨A, hA, rfl⟩ := mem_image.1 hZ; exact w hA)
    (by rw [card_image_of_injective _ q])
 have hψ : ∀ B, B ∈ (whirlMatroid r hr).dual.bases ↔
    B.map ψ.toEmbedding ∈ (whirlMatroid r hr).bases := by
  intro B; rw [q9]; have c : univ \ (univ \ B) = B := by ext z; simp
  refine ⟨fun h => by simpa [f, c] using w h, fun h => ?_⟩
  obtain ⟨A, hA, hfA⟩ := mem_image.1 (t.symm ▸ h)
  have o : A = univ \ B := q (by dsimp only [f] at hfA ⊢; rwa [c])
  exact o ▸ hA
 change (K.card = 3 ∧ (whirlMatroid r hr).dual.IsCircuit K) ↔ _
 rw [k3 ψ hψ K, ← card_map ψ.toEmbedding, zf r hr]
 exact ⟨fun ⟨i, hi⟩ => ⟨i, map_injective ψ.toEmbedding (hi.trans (j6 r (by omega) i).symm)⟩,
     fun ⟨i, hi⟩ => ⟨i, hi.symm ▸ j6 r (by omega) i⟩⟩
private theorem pab {V W E : Type*} [DecidableEq E]
   (ends : E → V × V) (q : V → W) (hq : Surjective q)
   (K A : Finset E)
   (t : ∀ u v : V, q u = q v ↔ ReflTransGen (gAdj ends K) u v) :
   gConn (fun e => (q (ends e).1, q (ends e).2)) A ↔ gConn ends (A ∪ K) := by
 let o : E → W × W := fun e => (q (ends e).1, q (ends e).2)
 have w : ∀ {u v : V}, ReflTransGen (gAdj ends K) u v → ReflTransGen (gAdj ends (A ∪ K)) u v :=
   fun h => zt subset_union_right h
 constructor
 · intro hconn u v
   have hstep : ∀ {w1 w2 : W}, ReflTransGen (gAdj o A) w1 w2 →
     ∀ {x y : V}, q x = w1 → q y = w2 → ReflTransGen (gAdj ends (A ∪ K)) x y := by
    intro w1 w2 hw; induction hw with
    | refl => intro x y hx hy; exact w ((t x y).1 (hx.trans hy.symm))
    | @tail b c _ hbc ih =>
     intro x y hx hy; obtain ⟨e, heA, hend⟩ := hbc; obtain ⟨z, hz⟩ := hq b
     refine (ih hx hz).trans ?_
     rcases hend with heq | heq
     · have h1 : q z = q (ends e).1 := hz.trans (mk.inj heq).1.symm
       have h2 : q (ends e).2 = q y := (mk.inj heq).2.trans hy.symm; exact (w ((t _ _).1 h1)).trans
         ((ReflTransGen.single ⟨e, mem_union_left K heA, inl rfl⟩).trans (w ((t _ _).1 h2)))
     · have h1 : q z = q (ends e).2 := hz.trans (mk.inj heq).2.symm
       have h2 : q (ends e).1 = q y := (mk.inj heq).1.trans hy.symm; exact (w ((t _ _).1 h1)).trans
         ((ReflTransGen.single ⟨e, mem_union_left K heA, inr rfl⟩).trans (w ((t _ _).1 h2)))
   exact hstep (hconn (q u) (q v)) rfl rfl
 · intro hconn w1 w2
   obtain ⟨u, rfl⟩ := hq w1; obtain ⟨v, rfl⟩ := hq w2
   have hstep : ∀ {x y : V}, ReflTransGen (gAdj ends (A ∪ K)) x y →
     ReflTransGen (gAdj o A) (q x) (q y) := by
    intro x y hxy; induction hxy with
    | refl => exact ReflTransGen.refl
    | @tail b c _ hbc ih =>
     obtain ⟨e, he, hend⟩ := hbc; rcases mem_union.1 he with heA | heK
     · refine ih.trans (ReflTransGen.single ⟨e, heA, ?_⟩)
       rcases hend with h | h
       · exact inl (Prod.ext (congrArg q (mk.inj h).1) (congrArg q (mk.inj h).2))
       · exact inr (Prod.ext (congrArg q (mk.inj h).1) (congrArg q (mk.inj h).2))
     · have l : q b = q c := (t b c).2 (ReflTransGen.single ⟨e, heK, hend⟩)
       exact l ▸ ih
   exact hstep (hconn u v)
private def z4 {r : ℕ} (h0 m : Fin r) : ℕ := (m.1 + r - (h0.1 + 1)) % r
private theorem ju {r : ℕ} (hr : 2 ≤ r) (h0 t : Fin r) (ht : t ≠ h0) :
   z4 h0 (q7 t) = z4 h0 t + 1 := by
 have c : t.1 ≠ h0.1 := fun h => ht (Fin.ext h)
 dsimp only [z4, q7]; by_cases h1 : t.1 + 1 < r
 · rw [mod_eq_of_lt h1]
   by_cases h2 : h0.1 + 1 ≤ t.1
   · rw [show t.1 + 1 + r - (h0.1 + 1) = r + (t.1 - (h0.1 + 1) + 1) by omega,
      show t.1 + r - (h0.1 + 1) = r + (t.1 - (h0.1 + 1)) by omega,
      add_mod_left, add_mod_left, mod_eq_of_lt (by omega), mod_eq_of_lt (by omega)]
   · rw [mod_eq_of_lt (by omega), mod_eq_of_lt (by omega)]; omega
 · have w : t.1 + 1 = r := by have := t.2; omega
   have q : h0.1 + 1 < r := by have := h0.2; omega
   have h1' : r - (h0.1 + 1) < r := by omega
   have h2' : t.1 + r - (h0.1 + 1) = r + (t.1 - (h0.1 + 1)) := by omega
   have h3' : t.1 - (h0.1 + 1) < r := by omega
   rw [w, mod_self, Nat.zero_add, h2', add_mod_left, mod_eq_of_lt h1', mod_eq_of_lt h3']; omega
private theorem gr {r : ℕ} (h0 : Fin r) : Injective (z4 h0) := fun a b hab => Fin.ext (by
  have hm : ∀ t : Fin r, z4 h0 t =
     if h0.1 + 1 ≤ t.1 then t.1 - (h0.1 + 1) else t.1 + r - (h0.1 + 1) := fun t => by
   dsimp only [z4]; split_ifs with h
   · rw [show t.1 + r - (h0.1 + 1) = r + (t.1 - (h0.1 + 1)) by omega,
      add_mod_left, mod_eq_of_lt (by omega)]
   · exact mod_eq_of_lt (by omega)
  rw [hm a, hm b] at hab; split_ifs at hab <;> omega)
private theorem cj {r : ℕ} (hr : 3 ≤ r) (K : Finset (Bool × Fin r))
  (h0 : Fin r) {u v : Option (Fin r)}
  (h5 : ReflTransGen (gAdj (wheelEnds r) K) u v)
  (o : kh (wheelEnds r) K u ≠ kh (wheelEnds r) K none)
  (l : kh (wheelEnds r) K u ≠ kh (wheelEnds r) K (some h0)) :
  ∃ a b : Fin r, u = some a ∧ v = some b ∧ ∀ m : Fin r, min (z4 h0 a) (z4 h0 b) ≤ z4 h0 m →
    z4 h0 m < max (z4 h0 a) (z4 h0 b) → (false, m) ∈ K := by
 induction h5 with
 | refl =>
  cases u with
  | none => exact (o rfl).elim
  | some a => exact ⟨a, a, rfl, rfl, fun _ h1 h2 => by omega⟩
 | @tail w z huw hwz ih =>
  obtain ⟨a, b, rfl, rfl, q⟩ := ih; obtain ⟨⟨c, t⟩, htK, htp⟩ := hwz; have h6 := qf.2 huw
  have h3 := qf.2 (huw.tail ⟨(c, t), htK, htp⟩); cases c
  · rcases htp with hp | hp
    · cases Option.some.inj (mk.inj hp).1.symm; cases (mk.inj hp).2.symm
      have hst := ju (by omega) h0 b fun h => l (h6.trans (h ▸ rfl))
      refine ⟨a, q7 b, rfl, rfl, fun m h1 h2 => ?_⟩
      by_cases hm : z4 h0 m = z4 h0 b
      · exact gr h0 hm ▸ htK
      · exact q m (by omega) (by omega)
    · have h7 := Option.some.inj (mk.inj hp).2.symm; cases (mk.inj hp).1.symm
      have hst := ju (by omega) h0 t fun h => l (h3.trans (h ▸ rfl))
      have hst' : z4 h0 b = z4 h0 t + 1 := h7.symm ▸ hst; clear hst
      refine ⟨a, t, rfl, rfl, fun m h1 h2 => ?_⟩
      by_cases hm : z4 h0 m = z4 h0 t
      · exact gr h0 hm ▸ htK
      · exact q m (by omega) (by omega)
  · rcases htp with hp | hp
    · cases (mk.inj hp).1
    · exact (o (h3.trans (by rw [← (mk.inj hp).1]))).elim
private theorem j4
  (M : FinMatroid E) (hr : M.rank = 1) (hE : Fintype.card E = 2) (hp : 0 < M.bcCount) :
  M.bcCount = 1 := by
 obtain ⟨A, hA⟩ := (zh M).1 hp; obtain ⟨h1, h2⟩ := mem_filter.1 hA; change univ \ A ∈ M.bases at h2
 have q : A ≠ univ \ A := fun h => by
  obtain ⟨a, ha⟩ := card_pos.1 (by rw [q4 M h1, hr]; omega)
  exact (mem_sdiff.1 (h ▸ ha)).2 ha
 have t : M.baseCobase = {A, univ \ A} := by
  ext B; refine ⟨fun hB => ?_, fun hB => ?_⟩
  · obtain ⟨a, rfl⟩ := card_eq_one.1 ((q4 M h1).trans hr)
    obtain ⟨b, rfl⟩ := card_eq_one.1 ((q4 M (mem_filter.1 hB).1).trans hr); by_cases w : b = a
    · exact w ▸ mem_insert_self _ _
    · refine mem_insert_of_mem (mem_singleton.2 (eq_of_subset_of_card_le (singleton_subset_iff.2
        (mem_sdiff.2 ⟨mem_univ b, notMem_singleton.2 w⟩)) ?_))
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hE, card_singleton, card_singleton]
  · have c : univ \ (univ \ A) = A := by ext z; simp
    rcases mem_insert.1 hB with rfl | hB'
    · exact hA
    · rw [mem_singleton.1 hB']
      exact mem_filter.2 ⟨h2, by rwa [c]⟩
 have o := qn M (by omega)
 have hc : M.baseCobase.card = 2 := by
  rw [t, card_insert_of_notMem (notMem_singleton.2 q), card_singleton]
 omega
private theorem jt (M : FinMatroid E) (hp : 0 < M.bcCount) (x : E) : M.IsIndep {x} := by
 obtain ⟨B, hB⟩ := (zh M).1 hp; obtain ⟨h1, h2⟩ := mem_filter.1 hB; by_cases hx : x ∈ B
 · exact ⟨B, h1, singleton_subset_iff.2 hx⟩
 · exact ⟨univ \ B, h2, singleton_subset_iff.2 (mem_sdiff.2 ⟨mem_univ x, hx⟩)⟩
private theorem pal (M : FinMatroid E) (hp : 0 < M.bcCount) (x : E) : ¬ M.IsCocircuit {x} :=
 fun hk => hk.1 (jt M.dual (by rwa [ki]) x)
private theorem ql {r : ℕ} (hr : 3 ≤ r) (U K : Finset (Bool × Fin r))
  (o : K ⊆ U) (l : (wheelMatroid r hr).IsIndep K)
  (t : (wheelMatroid r hr).rk U = r)
  (A : Finset {x : U // x ∉ (univ.filter (fun z : U => z.1 ∈ K))}) :
  A ∈ (((wheelMatroid r hr).restrict U).contract (univ.filter (fun z : U => z.1 ∈ K))).bases ↔
  (A.image (fun x => x.1.1) ∪ K) ∈ (wheelMatroid r hr).bases := by
 let C : Finset U := univ.filter (fun z : U => z.1 ∈ K)
 have w : C.image Subtype.val = K := by
  ext e; simp only [C, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
  exact ⟨fun ⟨_, _, h, rfl⟩ => h, fun h => ⟨e, o h, h, rfl⟩⟩
 have c : ((wheelMatroid r hr).restrict U).IsIndep C := by rwa [k4, w]
 rw [z7 _ Subset.rfl c ((q3 _ C).1 c).symm, qk, image_union, w, t]
 have q : (A.image Subtype.val).image Subtype.val = A.image (fun x => x.1.1) := image_image
 have hcard : (A.image Subtype.val ∪ C).card = (A.image (fun x => x.1.1) ∪ K).card := by
  rw [← card_image_of_injective (A.image Subtype.val ∪ C) Subtype.val_injective, image_union, q, w]
 rw [q, hcard, q6, qa]
private theorem jl {r d : ℕ} (hr : 3 ≤ r) (hdr : d ≤ r)
   (U K : Finset (Bool × Fin r)) (c : K ⊆ U) (h1 : (wheelMatroid r hr).IsIndep K)
   (o : K.card = r - d) (q : (U \ K).card = 2 * d) (t : (wheelMatroid r hr).rk U = r) :
   let C : Finset U := univ.filter (fun z : U => z.1 ∈ K)
   (((wheelMatroid r hr).restrict U).contract C).rank = d ∧
    Fintype.card {x : U // x ∉ C} = 2 * d := by
 intro C; have w : C.image Subtype.val = K := by
   ext e; simp only [C, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
   exact ⟨fun ⟨_, _, h, rfl⟩ => h, fun h => ⟨e, c h, h, rfl⟩⟩
 have l : ((wheelMatroid r hr).restrict U).IsIndep C := by rwa [k4, w]
 have h0 : C.card = r - d := by
   rw [← o, ← w, card_image_of_injective _ Subtype.val_injective]
 refine ⟨by
  rw [g6, f6, t, (q3 _ C).1 l, h0]; omega, ?_⟩
 rw [Fintype.card_subtype, ← q]; exact card_bij (fun z _ => z.1)
   (fun z hz => mem_sdiff.2 ⟨z.2, fun hK => (mem_filter.1 hz).2 (mem_filter.2 ⟨mem_univ z, hK⟩)⟩)
   (fun _ _ _ _ => Subtype.ext)
   (fun e he => ⟨⟨e, (mem_sdiff.1 he).1⟩, mem_filter.2
    ⟨mem_univ _, fun hC => (mem_sdiff.1 he).2 (mem_filter.1 hC).2⟩, rfl⟩)
private theorem fo {r : ℕ} (hr : 3 ≤ r) (U K : Finset (Bool × Fin r))
  (l : K ⊆ U) (h3 : (wheelMatroid r hr).IsIndep K) (o : (wheelMatroid r hr).rk U = r)
  (hp : 0 < (((wheelMatroid r hr).restrict U).contract
    (univ.filter (fun u : U => u.1 ∈ K))).bcCount)
  (x y : {z : U // z ∉ univ.filter (fun u : U => u.1 ∈ K)}) (hxy : x ≠ y) :
  (wheelMatroid r hr).IsIndep (insert x.1.1 K) ∧
  (wheelMatroid r hr).rk (U.erase y.1.1) = r ∧
  insert x.1.1 K ⊆ U.erase y.1.1 ∧
  IsMatroidIso ((((wheelMatroid r hr).restrict U).contract
    (univ.filter (fun u : U => u.1 ∈ K))).cdMinor x y)
    (((wheelMatroid r hr).restrict (U.erase y.1.1)).contract
      (univ.filter (fun u : U.erase y.1.1 => u.1 ∈ insert x.1.1 K))) := by
 let C : Finset U := univ.filter (fun u : U => u.1 ∈ K)
 let N := ((wheelMatroid r hr).restrict U).contract C
 let U1 := U.erase y.1.1; let K1 := insert x.1.1 K
 let C1 : Finset U1 := univ.filter (fun u : U1 => u.1 ∈ K1)
 have h8 := jt N hp x; have hb := pal N hp y
 have h5 : x.1.1 ≠ y.1.1 := fun h => hxy (Subtype.ext (Subtype.ext h))
 have h9 : y.1.1 ∉ K := fun h => y.2 (mem_filter.2 ⟨mem_univ _, h⟩)
 have q : K1 ⊆ U1 := fun z hz => (mem_insert.1 hz).elim (fun h => h ▸ mem_erase.2 ⟨h5, x.1.2⟩)
  (fun h => mem_erase.2 ⟨fun he => h9 (he ▸ h), l h⟩)
 have h0 : (wheelMatroid r hr).IsIndep K1 := by
  obtain ⟨B, hB, hxB⟩ := h8; exact ⟨_, (ql hr U K l h3 o B).1 hB, fun z hz => (mem_insert.1 hz).elim
      (fun h => h ▸ mem_union_left _ (mem_image.2 ⟨x, hxB (mem_singleton_self x), rfl⟩))
      (mem_union_right _)⟩
 have c : (wheelMatroid r hr).rk U1 = r := by
  obtain ⟨B, hB⟩ := (zh N).1 hp; obtain ⟨h1, h2⟩ := mem_filter.1 hB
  let A := if y ∈ B then univ \ B else B
  have hf : A ∈ N.bases := by dsimp only [A]; split_ifs <;> assumption
  have h6 : y ∉ A := by dsimp only [A]; split_ifs with h; exacts [fun hm => (mem_sdiff.1 hm).2 h, h]
  have hW := (ql hr U K l h3 o A).1 hf
  have h7 : A.image (fun t => t.1.1) ∪ K ⊆ U1 := fun z hz => by
    rcases mem_union.1 hz with ha | hk
    · obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
      exact mem_erase.2 ⟨fun h => h6 (Subtype.ext (Subtype.ext h) ▸ hw), w.1.2⟩
    · exact mem_erase.2 ⟨fun h => h9 (h ▸ hk), l hk⟩
  refine le_antisymm ((z6 (wheelMatroid r hr) U1).trans_eq (qa r hr)) ?_
  have hm := zw (wheelMatroid r hr) h7; rwa [(q3 _ _).1 ⟨_, hW, Subset.rfl⟩, q4 _ hW, qa] at hm
 refine ⟨h0, c, q, ?_⟩
 let ψ : {z : {z : U // z ∉ C} // z ≠ x ∧ z ≠ y} ≃ {u : U1 // u ∉ C1} := {
    toFun := fun w => ⟨⟨w.1.1.1, mem_erase.2
      ⟨fun h => w.2.2 (Subtype.ext (Subtype.ext h)), w.1.1.2⟩⟩, fun h =>
      (mem_insert.1 (mem_filter.1 h).2).elim (fun hx => w.2.1 (Subtype.ext (Subtype.ext hx)))
        (fun hk => w.1.2 (mem_filter.2 ⟨mem_univ _, hk⟩))⟩
    invFun := fun w => ⟨⟨⟨w.1.1, mem_of_mem_erase w.1.2⟩, fun h => w.2 (mem_filter.2 ⟨mem_univ _,
        mem_insert_of_mem (mem_filter.1 h).2⟩)⟩,
      ⟨fun h => w.2 (mem_filter.2 ⟨mem_univ _,
        (congrArg (fun t => t.1.1) h).symm ▸ mem_insert_self x.1.1 K⟩),
       fun h => ne_of_mem_erase w.1.2 (congrArg (fun t => t.1.1) h)⟩⟩
    left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
 refine ⟨ψ, fun A => ?_⟩
 rw [qr N hxy h8 hb, ql hr U K l h3 o, ql hr U1 K1 q h0 c]
 have hg : (A.map ψ.toEmbedding).image (fun u => u.1.1) ∪ K1 =
    (insert x (A.image Subtype.val)).image (fun u => u.1.1) ∪ K := by
  ext z; constructor
  · intro hz; rcases mem_union.1 hz with h1 | h2
    · obtain ⟨_, hu, rfl⟩ := mem_image.1 h1; obtain ⟨w, hw, rfl⟩ := mem_map.1 hu
      exact mem_union_left _ (mem_image.2 ⟨w.1, mem_insert_of_mem (mem_image_of_mem _ hw), rfl⟩)
    · rcases mem_insert.1 h2 with rfl | hk
      · exact mem_union_left _ (mem_image.2 ⟨x, mem_insert_self _ _, rfl⟩)
      · exact mem_union_right _ hk
  · intro hz; rcases mem_union.1 hz with h1 | hk
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 h1
      rcases mem_insert.1 hu with rfl | ha
      · exact mem_union_right _ (mem_insert_self _ _)
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 ha
        exact mem_union_left _ (mem_image.2 ⟨ψ w, mem_map_of_mem _ hw, rfl⟩)
    · exact mem_union_right _ (mem_insert_of_mem hk)
 rw [hg]
private theorem j7 : ∀ d {r : ℕ} (hr : 3 ≤ r), 1 ≤ d → d ≤ r →
   ∀ U K : Finset (Bool × Fin r), K ⊆ U → (wheelMatroid r hr).IsIndep K →
    K.card = r - d → (U \ K).card = 2 * d → (wheelMatroid r hr).rk U = r →
    (∃ h₀ : Fin r, (true, h₀) ∈ K) →
    (((wheelMatroid r hr).restrict U).contract (univ.filter (·.1 ∈ K))).bcCount = 0 ∨
    (((wheelMatroid r hr).restrict U).contract (univ.filter (·.1 ∈ K))).bcCount = 2 ^ (d - 1)
 | 0, _, _, hd, _ => by omega
 | d + 1, r, hr, _, hdr => fun U K hKU hKi hKc hUKc hrkU ⟨h₀, hh0K⟩ => by
  let C : Finset U := univ.filter (·.1 ∈ K)
  let N := ((wheelMatroid r hr).restrict U).contract C
  obtain ⟨hNr, hFc⟩ := jl hr hdr U K hKU hKi hKc hUKc hrkU
  by_cases h0 : N.bcCount = 0; · exact inl h0
  right; have hp := Nat.pos_of_ne_zero h0
  cases d with
  | zero => exact j4 N hNr hFc hp
  | succ d' =>
   let q := kh (wheelEnds r) K; let S := (univ.image q).erase (q none)
   have hSc : S.card = d' + 2 := by
    obtain ⟨B, hB, hKB⟩ := hKi; obtain ⟨hBc, hBco⟩ := (qh r hr B).1 hB
    have hy := c9 (wheelEnds r) hKB (by rw [card_option, Fintype.card_fin, hBc]) hBco
    have hc : S.card + 1 = (univ.image q).card :=
      card_erase_add_one (mem_image_of_mem q (mem_univ none))
    rw [card_option, Fintype.card_fin, hKc] at hy; have uf : d' + 2 ≤ r := hdr
    change (univ.image q).card + (r - (d' + 2)) = r + 1 at hy; omega
   have u0 : q (some h₀) = q none := qf.2 (.single ⟨(true, h₀), hh0K, inr rfl⟩)
   have t : ∀ {A : Finset {x : U // x ∉ C}} {e : Bool × Fin r},
      A ∈ N.bases → e ∈ A.image (·.1.1) ∪ K →
      ReflTransGen (gAdj (wheelEnds r) ((A.image (·.1.1) ∪ K).erase e))
        (wheelEnds r e).1 (wheelEnds r e).2 → False := fun {A e} hA ue u6 => by
    obtain ⟨hBc, hBco⟩ := (qh r hr _).1 ((ql hr U K hKU hKi hrkU A).1 hA)
    have hle := f5 (wheelEnds r) _ fun u v => by
      induction hBco u v with
      | refl => exact .refl
      | tail _ hs ih =>
        obtain ⟨f, hf, hfp⟩ := hs; by_cases fe : f = e
        · subst fe; rcases hfp with h1 | h1
          · exact (mk.inj h1).2 ▸ ih.trans ((mk.inj h1).1 ▸ u6)
          · exact (mk.inj h1).1 ▸ ih.trans ((mk.inj h1).2 ▸ kt u6)
        · exact ih.tail ⟨f, mem_erase.2 ⟨fe, hf⟩, hfp⟩
    have u8 := card_erase_add_one ue
    rw [card_option, Fintype.card_fin] at hle; rw [hBc] at u8; omega
   have u9 : ∀ e ∈ U \ K, q (wheelEnds r e).1 ≠ q (wheelEnds r e).2 := fun e he hq => by
    let w : {z : U // z ∉ C} := ⟨⟨e, (mem_sdiff.1 he).1⟩,
      fun h => (mem_sdiff.1 he).2 (mem_filter.1 h).2⟩
    obtain ⟨A, hA, hw⟩ := jt N hp w
    exact t hA (mem_union_left _ (mem_image.2 ⟨w, hw (by simp), rfl⟩)) (zt (fun z hz => mem_erase.2
        ⟨fun h => (mem_sdiff.1 he).2 (by rwa [h] at hz), mem_union_right _ hz⟩)
        (qf.1 hq))
   have c : ∀ {i j : Fin r}, (false, i) ∉ K → (false, j) ∉ K →
      q (some i) = q (some j) → q (some i) ≠ q none → i = j := fun {i j} hi hj hv u7 => by
    obtain ⟨_, _, ha, hb, h5⟩ := cj hr K h₀ (qf.1 hv) u7 fun h => u7 (h.trans u0)
    cases Option.some.inj ha; cases Option.some.inj hb
    rcases lt_trichotomy (z4 h₀ i) (z4 h₀ j) with h | h | h
    exacts [(hi (h5 i (by omega) (by omega))).elim, gr h₀ h, (hj (h5 j (by omega) (by omega))).elim]
   let P := (U \ K).filter fun e => q (wheelEnds r e).1 ≠ q none ∧ q (wheelEnds r e).2 ≠ q none
   have ua : P.card + 1 ≤ d' + 2 := by
    let NH : Finset (Fin r) := univ.filter fun m => q (some m) ≠ q none
    have ub : NH.Nonempty := by
      obtain ⟨_, hC⟩ := card_pos.1 (by rw [hSc]; omega)
      obtain ⟨_ | m, _, rfl⟩ := mem_image.1 (mem_of_mem_erase hC)
      exacts [(ne_of_mem_erase hC rfl).elim, ⟨m, mem_filter.2 ⟨mem_univ m, ne_of_mem_erase hC⟩⟩]
    obtain ⟨m0, hm0, heq⟩ := mem_image.1 (max'_mem (NH.image (z4 h₀)) (ub.image _))
    have o := (mem_filter.1 hm0).2; have u3 : q (some (q7 m0)) = q none := of_not_not fun hn => by
      have := heq ▸ Finset.le_max' (NH.image (z4 h₀)) _
        (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hn⟩))
      have := ju (by omega) h₀ m0 fun h => o (h ▸ u0); omega
    have hg : (false, m0) ∉ K := fun hk => o ((show q (some m0) = q (some (q7 m0)) from qf.2
        (ReflTransGen.single ⟨(false, m0), hk, inl rfl⟩)).trans u3)
    have hle : P.card ≤ (S.erase (q (some m0))).card :=
      card_le_card_of_injOn (fun e => q (wheelEnds r e).1) (fun ⟨b, i⟩ he => by
          obtain ⟨hu, h1, h2⟩ := mem_filter.1 he; cases b; swap; · exact (h1 rfl).elim
          exact mem_erase.2 ⟨fun h => h2 (c (mem_sdiff.1 hu).2 hg h h1 ▸ u3),
            mem_erase.2 ⟨h1, mem_image_of_mem q (mem_univ _)⟩⟩)
        fun ⟨b1, i1⟩ h1 ⟨b2, i2⟩ h2 h => by
          obtain ⟨u1, a1, _⟩ := mem_filter.1 h1; obtain ⟨u2, a2, _⟩ := mem_filter.1 h2
          cases b1 <;> cases b2
          exacts [Prod.ext rfl (c (mem_sdiff.1 u1).2 (mem_sdiff.1 u2).2 h a1),
            (a2 rfl).elim, (a1 rfl).elim, (a1 rfl).elim]
    have := card_erase_add_one (show q (some m0) ∈ S from
      mem_erase.2 ⟨o, mem_image_of_mem q (mem_univ _)⟩); omega
   let Q := (U \ K) \ P
   let tgt (e : Bool × Fin r) :=
    if q (wheelEnds r e).1 = q none then q (wheelEnds r e).2 else q (wheelEnds r e).1
   have hh : S.card < Q.card := by
    have hs := card_sdiff_add_card_eq_card (show P ⊆ U \ K from filter_subset _ _)
    change Q.card + P.card = _ at hs; omega
   have hl : ∀ e ∈ Q, tgt e ∈ S ∧ ((q (wheelEnds r e).1 = q none ∧ q (wheelEnds r e).2 = tgt e) ∨
      (q (wheelEnds r e).2 = q none ∧ q (wheelEnds r e).1 = tgt e)) := fun e he => by
    obtain ⟨hu, hP⟩ := mem_sdiff.1 he; have := u9 e hu; by_cases h1 : q (wheelEnds r e).1 = q none
    · refine ⟨?_, inl ⟨h1, (if_pos h1).symm⟩⟩
      dsimp only [tgt]; rw [if_pos h1]; exact mem_erase.2 ⟨fun h => this (h1.trans h.symm),
        mem_image_of_mem q (mem_univ _)⟩
    · refine ⟨?_, inr ⟨of_not_not fun h2 => hP (mem_filter.2 ⟨hu, h1, h2⟩), (if_neg h1).symm⟩⟩
      dsimp only [tgt]; rw [if_neg h1]; exact mem_erase.2 ⟨h1, mem_image_of_mem q (mem_univ _)⟩
   obtain ⟨e1, he1, e2, he2, hne, h6⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hh fun e he => (hl e he).1
   have u1 := (mem_sdiff.1 he1).1; have u2 := (mem_sdiff.1 he2).1
   let x : {z : U // z ∉ C} := ⟨⟨e1, (mem_sdiff.1 u1).1⟩,
    fun h => (mem_sdiff.1 u1).2 (mem_filter.1 h).2⟩
   let y : {z : U // z ∉ C} := ⟨⟨e2, (mem_sdiff.1 u2).1⟩,
    fun h => (mem_sdiff.1 u2).2 (mem_filter.1 h).2⟩
   have hxy : x ≠ y := fun h => hne (congrArg (·.1.1) h)
   have hm : N.IsCircuit {x, y} := ⟨fun ⟨A, hA, h9⟩ => by
    let D := (A.image (·.1.1) ∪ K).erase e2
    have l : K ⊆ D := fun w hw => mem_erase.2
      ⟨fun h => (mem_sdiff.1 u2).2 (h ▸ hw), mem_union_right _ hw⟩
    have h3 : e1 ∈ D := mem_erase.2 ⟨hne, mem_union_left _ (mem_image.2 ⟨x, h9 (by simp), rfl⟩)⟩
    have u4 : ∀ w, q w = tgt e1 → ReflTransGen (gAdj (wheelEnds r) D) none w :=
      fun w hw => (hl e1 he1).2.elim (fun ⟨h1, h2⟩ => ((zt l (qf.1 h1.symm)).tail
          ⟨e1, h3, inl rfl⟩).trans (zt l (qf.1 (h2.trans hw.symm))))
        fun ⟨h1, h2⟩ => ((zt l (qf.1 h1.symm)).tail
          ⟨e1, h3, inr rfl⟩).trans (zt l (qf.1 (h2.trans hw.symm)))
    exact t hA (mem_union_left _ (mem_image.2 ⟨y, h9 (by simp), rfl⟩)) ((hl e2 he2).2.elim
        (fun ⟨h1, h2⟩ => (zt l (qf.1 h1)).trans (u4 _ (h2.trans h6.symm)))
        fun ⟨h1, h2⟩ => (kt (u4 _ (h2.trans h6.symm))).trans (zt l (qf.1 h1.symm))),
    fun z hz => by
             rcases mem_insert.1 hz with rfl | hz'
             · rw [erase_insert (by simp [hxy])]; exact jt N hp y
             · rw [mem_singleton.1 hz', pair_comm,
                erase_insert (by simp [hxy.symm])]; exact jt N hp x⟩
   have u5 := kx N (by rw [hNr]; omega) hxy hm
   obtain ⟨ho, h7, h8, ht⟩ := fo hr U K hKU hKi hrkU hp x y hxy
   have uc : (U.erase e2 \ insert e1 K).card = 2 * (d' + 1) := by
    rw [show U.erase e2 \ insert e1 K = ((U \ K).erase e2).erase e1 from Finset.ext fun z =>
      ⟨fun h => by
             obtain ⟨h1, h2⟩ := mem_sdiff.1 h
             exact mem_erase.2 ⟨fun e => h2 (e ▸ mem_insert_self _ _),
               mem_erase.2 ⟨(mem_erase.1 h1).1, mem_sdiff.2
                ⟨(mem_erase.1 h1).2, fun k => h2 (mem_insert_of_mem k)⟩⟩⟩,
       fun h => by
             obtain ⟨n1, h'⟩ := mem_erase.1 h; obtain ⟨n2, h''⟩ := mem_erase.1 h'
             exact mem_sdiff.2 ⟨mem_erase.2 ⟨n2, (mem_sdiff.1 h'').1⟩,
               fun m => (mem_insert.1 m).elim n1 (mem_sdiff.1 h'').2⟩⟩,
      card_erase_of_mem (mem_erase.2 ⟨hne, u1⟩),
      card_erase_of_mem u2, hUKc]; omega
   have ud := (qi ht).symm ▸ j7 (d' + 1) hr (by omega) (by omega) (U.erase e2) (insert e1 K) h8 ho
    (by rw [card_insert_of_notMem (mem_sdiff.1 u1).2, hKc]; omega) uc h7
    ⟨h₀, mem_insert_of_mem hh0K⟩
   rw [u5, ud.resolve_left (by intro h; rw [h] at u5; omega)]
   exact (pow_succ' 2 d').symm
private theorem j0 {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) (hdr : d ≤ r)
   (U K : Finset (Bool × Fin r)) (q : K ⊆ U) (o : (wheelMatroid r hr).IsIndep K)
   (h2 : K.card = r - d) (l : (U \ K).card = 2 * d) (hrkU : (wheelMatroid r hr).rk U = r)
   (h0 : ¬ (K ⊆ rimEdges r ∧ rimEdges r ⊆ U)) :
   (((wheelMatroid r hr).restrict U).contract (univ.filter (·.1 ∈ K))).bcCount = 0 ∨
   (((wheelMatroid r hr).restrict U).contract (univ.filter (·.1 ∈ K))).bcCount = 2 ^ (d - 1) := by
 by_cases h3 : K ⊆ rimEdges r
 · obtain ⟨e, heR, heU⟩ : ∃ e ∈ rimEdges r, e ∉ U := of_not_not fun ha =>
     h0 ⟨h3, fun e he => of_not_not fun hn => ha ⟨e, he, hn⟩⟩
   let φ := qx r (by omega)
   let U' := (univ \ K).map φ.toEmbedding; let K' := (univ \ U).map φ.toEmbedding
   have hK'U' : K' ⊆ U' := map_subset_map.2 (sdiff_subset_sdiff Subset.rfl q)
   obtain ⟨I, _, hIU, hIi, hIc⟩ := qd (wheelMatroid r hr) (zz _) (empty_subset U)
   have t : (wheelMatroid r hr).IsIndep K' := ⟨_, kq r hr I
     ((q6 _ I).2 ⟨hIi, hIc.trans (hrkU.trans (qa r hr).symm)⟩),
     map_subset_map.2 (sdiff_subset_sdiff Subset.rfl hIU)⟩
   have h5 := card_sdiff_add_card_eq_card q; have c : K'.card = r - d := by
     rw [card_map, card_sdiff_of_subset (subset_univ U), card_univ, qe]; omega
   have hU'K' : (U' \ K').card = 2 * d := by
     have h := card_sdiff_add_card_eq_card hK'U'
     rw [c, card_map, card_sdiff_of_subset (subset_univ K), card_univ, qe, h2] at h; omega
   have hrkU' : (wheelMatroid r hr).rk U' = r := le_antisymm ((z6 _ U').trans_eq (qa r hr)) (by
      obtain ⟨B, hB, hKB⟩ := o; have hB' := kq r hr B hB; have hm := zw (wheelMatroid r hr)
       (show (univ \ B).map φ.toEmbedding ⊆ U' from
         map_subset_map.2 (sdiff_subset_sdiff Subset.rfl hKB))
      rw [(q3 (wheelMatroid r hr) _).1 ⟨_, hB', Subset.rfl⟩,
       q4 (wheelMatroid r hr) hB', qa] at hm; exact hm)
   let C : Finset U := univ.filter (·.1 ∈ K)
   let C' : Finset U' := univ.filter (·.1 ∈ K')
   let ψ : {z : U // z ∉ C} ≃ {z : U' // z ∉ C'} := {
      toFun := fun w => ⟨⟨φ w.1.1, mem_map_of_mem _ (mem_sdiff.2
       ⟨mem_univ _, fun hk => w.2 (by simp [C, hk])⟩)⟩, fun h => by
       have := (mem_filter.1 h).2; simp [K', w.1.2] at this⟩
      invFun := fun w => ⟨⟨φ.symm w.1.1, of_not_not fun hn => w.2 (mem_filter.2
       ⟨mem_univ _, mem_map.2 ⟨_, mem_sdiff.2 ⟨mem_univ _, hn⟩,
         φ.apply_symm_apply _⟩⟩)⟩, fun h => by
       have := w.1.2; simp [U', mem_map_equiv, (mem_filter.1 h).2] at this⟩
      left_inv := fun w => Subtype.ext (Subtype.ext (φ.symm_apply_apply w.1.1))
      right_inv := fun w => Subtype.ext (Subtype.ext (φ.apply_symm_apply w.1.1)) }
   have h1 : IsMatroidIso (((wheelMatroid r hr).restrict U).contract C).dual
      (((wheelMatroid r hr).restrict U').contract C') := ⟨ψ, fun A => by
     rw [q9, ql hr U K q o hrkU, ql hr U' K' hK'U' t hrkU']; let S := A.image (·.1.1) ∪ (univ \ U)
     refine (Eq.to_iff (congrArg (· ∈ (wheelMatroid r hr).bases) (show _ = univ \ S by
       ext z; by_cases zK : z ∈ K
       · simp [S, zK, q zK, show ∀ w : {x : U // x ∉ C}, w.1.1 ≠ z from
          fun w h => w.2 (by simp [C, h, zK])]
       by_cases zU : z ∈ U
       · let wz : {x : U // x ∉ C} := ⟨⟨z, zU⟩, by simp [C, zK]⟩
         have hm : ∀ T : Finset {x : U // x ∉ C}, z ∈ T.image (·.1.1) ↔ wz ∈ T := fun T =>
          ⟨fun h => by
             obtain ⟨w, hw, he⟩ := mem_image.1 h
             rwa [show w = wz from Subtype.ext (Subtype.ext he)] at hw,
           fun h => mem_image.2 ⟨wz, h, rfl⟩⟩
         simp only [S, mem_union, mem_sdiff, mem_univ,
          zK, zU, not_true_eq_false, and_false, or_false, true_and]
         exact (hm _).trans ((mem_sdiff.trans (and_iff_right (mem_univ _))).trans
          (not_congr (hm _).symm))
       · simp only [S, mem_union, mem_sdiff, mem_univ,
          zK, zU, not_false_eq_true, and_true, or_true, not_true_eq_false, or_false,
          true_and, iff_false, mem_image, not_exists, not_and]
         exact fun w _ h => zU (h ▸ w.1.2)))).trans
      ((gg r hr S).trans (Eq.to_iff (congrArg (· ∈ (wheelMatroid r hr).bases) (by
         ext z; simp only [S, K', mem_union, mem_image, mem_map, mem_sdiff,
          mem_univ, true_and, coe_toEmbedding]
         exact ⟨fun ⟨a, ha, he⟩ => ha.elim
            (fun ⟨w, hw, hw'⟩ => inl ⟨ψ w, ⟨w, hw, rfl⟩, by change φ w.1.1 = z; rwa [hw']⟩)
            fun h => inr ⟨a, h, he⟩,
          fun h => h.elim (fun ⟨_, ⟨w, hw, rfl⟩, he⟩ => ⟨w.1.1, inl ⟨w, hw, rfl⟩, he⟩)
            fun ⟨a, h, he⟩ => ⟨a, inr h, he⟩⟩))))⟩
   rw [← ki, qi h1]; exact j7 d hr hd hdr U' K' hK'U' t c hU'K' hrkU'
     ⟨q7 e.2, mem_map.2 ⟨e, mem_sdiff.2 ⟨mem_univ e, heU⟩,
      by rw [show e = (false, e.2) from Prod.ext (mem_filter.1 heR).2 rfl]; rfl⟩⟩
 · obtain ⟨⟨_ | _, i⟩, hsK, hsR⟩ : ∃ s ∈ K, s ∉ rimEdges r := of_not_not fun ha =>
     h3 fun s hs => of_not_not fun hn => ha ⟨s, hs, hn⟩
   · exact (hsR (by simp [rimEdges])).elim
   · exact j7 d hr hd hdr U K q o h2 l hrkU ⟨i, hsK⟩
private def zp (r : ℕ) (k : Fin r) : Bool × Fin r ≃ Bool × Fin r := {
  toFun := fun p => (p.1, ⟨(p.2.1 + r - k.1) % r, mod_lt _ (Nat.zero_lt_of_lt k.2)⟩)
  invFun := fun p => (p.1, ⟨(p.2.1 + k.1) % r, mod_lt _ (Nat.zero_lt_of_lt k.2)⟩)
  left_inv := fun ⟨b, i⟩ => Prod.ext rfl (Fin.ext (by
   dsimp only; rw [mod_add_mod]; by_cases h : k.1 ≤ i.1
   · rw [show i.1 + r - k.1 + k.1 = r + i.1 by omega, add_mod_left, mod_eq_of_lt i.2]
   · rw [show i.1 + r - k.1 + k.1 = r + i.1 by omega, add_mod_left, mod_eq_of_lt i.2]))
  right_inv := fun ⟨b, i⟩ => Prod.ext rfl (Fin.ext (by
   dsimp only; have hr : 0 < r := Nat.zero_lt_of_lt k.2; by_cases h : i.1 + k.1 < r
   · rw [mod_eq_of_lt h, show i.1 + k.1 + r - k.1 = r + i.1 by omega,
      add_mod_left, mod_eq_of_lt i.2]
   · have h2 := i.2; have h3 := k.2
     have hmd : (i.1 + k.1) % r = i.1 + k.1 - r := by
      conv_lhs => rw [show i.1 + k.1 = r + (i.1 + k.1 - r) by omega]
      rw [add_mod_left, mod_eq_of_lt (by omega)]
     rw [hmd, show i.1 + k.1 - r + r - k.1 = i.1 by omega, mod_eq_of_lt h2])) }
private theorem cl {r : ℕ} (hr : 3 ≤ r) (k : Fin r) (B : Finset (Bool × Fin r)) :
  B ∈ (wheelMatroid r hr).bases ↔ B.map (zp r k).toEmbedding ∈ (wheelMatroid r hr).bases := by
 have hn : ∀ i : Fin r, q7 ((zp r k (false, i)).2) = (zp r k (false, q7 i)).2 :=
  fun i => Fin.ext (by
   dsimp only [zp, q7, coe_fn_mk]; rw [mod_add_mod]; by_cases h1 : i.1 + 1 < r
   · rw [mod_eq_of_lt h1, show i.1 + r - k.1 + 1 = i.1 + 1 + r - k.1 by omega]
   · rw [show i.1 + 1 = r by omega, mod_self, Nat.zero_add,
       show i.1 + r - k.1 + 1 = r + (r - k.1) by omega, add_mod_left])
 have w : ∀ (e : Bool × Fin r ≃ Bool × Fin r) (vf : Fin r ≃ Fin r),
   (∀ b i, e (b, i) = (b, vf i)) → (∀ i, q7 (vf i) = vf (q7 i)) →
   ∀ A, A ∈ (wheelMatroid r hr).bases → A.map e.toEmbedding ∈ (wheelMatroid r hr).bases :=
  fun e vf he t A hA => by
   obtain ⟨hc, hco⟩ := (qh r hr A).1 hA; refine (qh r hr _).2 ⟨(card_map _).trans hc, fun u v => ?_⟩
   let vo : Option (Fin r) ≃ Option (Fin r) := optionCongr vf
   have c := hco (vo.symm u) (vo.symm v)
   suffices ∀ p q, ReflTransGen (gAdj (wheelEnds r) A) p q →
       ReflTransGen (gAdj (wheelEnds r) (A.map e.toEmbedding)) (vo p) (vo q) by
     simpa using this _ _ c
   intro p q h; induction h with
   | refl => exact ReflTransGen.refl
   | tail _ hs ihs =>
     obtain ⟨⟨_ | _, i⟩, hi, hsp⟩ := hs
     · refine ihs.tail ⟨e (false, i), mem_map_of_mem _ hi, ?_⟩
       rcases hsp with h1 | h1 <;> rw [← (mk.inj h1).1, ← (mk.inj h1).2]
       · exact inl (by rw [he]; exact Prod.ext rfl (congrArg some (t i)))
       · exact inr (by rw [he]; exact Prod.ext rfl (congrArg some (t i)))
     · refine ihs.tail ⟨e (true, i), mem_map_of_mem _ hi, ?_⟩
       rcases hsp with h1 | h1 <;> rw [← (mk.inj h1).1, ← (mk.inj h1).2]
       · exact inl (by simp [vo, he, wheelEnds])
       · exact inr (by simp [vo, he, wheelEnds])
 let vf : Fin r ≃ Fin r := {
   toFun := fun i => (zp r k (false, i)).2
   invFun := fun i => ((zp r k).symm (false, i)).2
   left_inv := fun i => congrArg Prod.snd ((zp r k).left_inv (false, i))
   right_inv := fun i => congrArg Prod.snd ((zp r k).right_inv (false, i)) }
 refine ⟨w (zp r k) vf (fun _ _ => rfl) hn B, fun h => ?_⟩
 have h2 := w (zp r k).symm vf.symm (fun _ _ => rfl)
  (fun i => vf.injective (by rw [vf.apply_symm_apply]; exact (hn (vf.symm i)).symm.trans (congrArg
                              q7 (vf.apply_symm_apply i)))) _ h
 have o : (B.map (zp r k).toEmbedding).map (zp r k).symm.toEmbedding = B := by
  ext z; simp
 rwa [o] at h2
private theorem j3 {m : ℕ} (hm : 3 ≤ m) :
  let r := m + 1
  let hr : 3 ≤ r := by omega
  let e0 : Bool × Fin r := (false, ⟨0, by omega⟩)
  let f0 : Bool × Fin r := (true, ⟨0, by omega⟩)
  ∃ ψ : {z : Bool × Fin r // z ≠ e0 ∧ z ≠ f0} ≃ Bool × Fin m,
    (∀ w, (ψ w).1 = w.1.1 ∧ (ψ w).2.1 = w.1.2.1 - 1) ∧
    ∀ A, A ∈ ((wheelMatroid r hr).cdMinor e0 f0).bases ↔
      A.map ψ.toEmbedding ∈ (wheelMatroid m hm).bases := by
 intro r hr e0 f0; let i0 : Fin r := ⟨0, by omega⟩
 have hg : e0 ≠ f0 := fun h => Bool.noConfusion (mk.inj h).1
 have l := q5 _ (zl r hr) e0; have h0 : ¬ (wheelMatroid r hr).IsCocircuit {f0} := fun h => by
  have := ka r hr _ h; simp at this
 have h3 : ∀ w : {z : Bool × Fin r // z ≠ e0 ∧ z ≠ f0}, w.1.2.1 ≠ 0 := fun ⟨⟨b, i⟩, h1, h2⟩ h => by
  cases b <;> [exact h1 (Prod.ext rfl (Fin.ext h)); exact h2 (Prod.ext rfl (Fin.ext h))]
 let ψ : {z : Bool × Fin r // z ≠ e0 ∧ z ≠ f0} ≃ Bool × Fin m := {
    toFun := fun w => (w.1.1, ⟨w.1.2.1 - 1, by have := h3 w; omega⟩)
    invFun := fun p => ⟨(p.1, ⟨p.2.1 + 1, by omega⟩),
      ⟨fun h => by have := congrArg (fun x => x.2.1) h; dsimp only [e0, i0] at this; omega,
       fun h => by have := congrArg (fun x => x.2.1) h; dsimp only [f0, i0] at this; omega⟩⟩
    left_inv := fun w => Subtype.ext (Prod.ext rfl (Fin.ext (by have := h3 w; dsimp only; omega)))
    right_inv := fun _ => Prod.ext rfl (Fin.ext rfl) }
 let q : Option (Fin r) → Option (Fin m)
  | none => none
  | some i => some ⟨if i.1 = 0 then 0 else i.1 - 1, by have := i.2; split_ifs <;> omega⟩
 have hh : Surjective q := fun v => by
  cases v with
  | none => exact ⟨none, rfl⟩
  | some j => exact ⟨some ⟨j.1 + 1, by omega⟩, by simp [q]⟩
 have t : q7 i0 = ⟨1, by omega⟩ := Fin.ext (by dsimp only [q7, i0]; exact mod_eq_of_lt (by omega))
 have h5 : ∀ u v, q u = q v ↔ ReflTransGen (gAdj (wheelEnds r) {e0}) u v := by
  have h7 : ReflTransGen (gAdj (wheelEnds r) {e0}) (some i0) (some ⟨1, by omega⟩) :=
    t ▸ ReflTransGen.single ⟨e0, mem_singleton_self e0, inl rfl⟩
  intro u v; refine ⟨fun h => ?_, fun h => ?_⟩
  · cases u with
    | none => cases v <;> [exact ReflTransGen.refl; simp [q] at h]
    | some a =>
      cases v with
      | none => simp [q] at h
      | some b =>
        have hv := congrArg Fin.val (Option.some.inj h); dsimp only at hv; by_cases h8 : a = b
        · exact h8 ▸ ReflTransGen.refl
        · have : (a = i0 ∧ b = ⟨1, by omega⟩) ∨ (a = ⟨1, by omega⟩ ∧ b = i0) := by
            simp only [Fin.ext_iff, i0] at h8 ⊢; split_ifs at hv <;> omega
          rcases this with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [ha, hb]; exact h7
          · rw [ha, hb]; exact kt h7
  · induction h with
    | refl => rfl
    | tail _ hs ihs =>
      obtain ⟨_, hf, hp⟩ := hs; rw [mem_singleton.1 hf] at hp; refine ihs.trans ?_
      have h9 : q (wheelEnds r e0).1 = q (wheelEnds r e0).2 := by
        change q (some i0) = q (some (q7 i0)); rw [t]; simp [q, i0]
      rcases hp with h1 | h1 <;> rw [← (mk.inj h1).1, ← (mk.inj h1).2]
      · exact h9
      · exact h9.symm
 have c : ∀ w : {z : Bool × Fin r // z ≠ e0 ∧ z ≠ f0},
    (q (wheelEnds r w.1).1, q (wheelEnds r w.1).2) = wheelEnds m (ψ w) := fun w => by
  have hw := h3 w; rcases w with ⟨⟨_ | _, i⟩, h1, h2⟩
  · dsimp only [wheelEnds, q, ψ, coe_fn_mk] at hw ⊢
    refine Prod.ext (by simp [hw]) (congrArg some (Fin.ext ?_))
    dsimp only [q7]; by_cases hl : i.1 = m
    · simp [hl, show m + 1 = r from rfl, show m - 1 + 1 = m by omega]
    · have hi : i.1 + 1 < r := by have := i.2; omega
      have h6 : i.1 < m := by have := i.2; omega
      simp only [mod_eq_of_lt hi, show i.1 + 1 ≠ 0 by omega, ↓reduceIte,
        show i.1 - 1 + 1 = i.1 by omega, mod_eq_of_lt h6, Nat.add_sub_cancel]
  · dsimp only [wheelEnds, q, ψ, coe_fn_mk] at hw ⊢; simp [hw]
 refine ⟨ψ, fun _ => ⟨rfl, rfl⟩, fun A => ?_⟩
 rw [qr _ hg l h0, qh r hr, qh m hm, card_map]; have hj : e0 ∉ A.image Subtype.val := fun h => by
  obtain ⟨w, _, hw⟩ := mem_image.1 h; exact w.2.1 hw
 rw [card_insert_of_notMem hj, card_image_of_injective A Subtype.val_injective]
 refine and_congr (by dsimp only [r]; omega) ?_
 have hu : A.image Subtype.val ∪ ({e0} : Finset _) = insert e0 (A.image Subtype.val) := by
  ext z; simp only [mem_union, mem_singleton, mem_insert, or_comm]
 rw [← hu, ← pab (wheelEnds r) q hh {e0} _ h5]; have o : ∀ p1 p2,
    gAdj (fun e => (q (wheelEnds r e).1, q (wheelEnds r e).2)) (A.image Subtype.val) p1 p2 ↔
    gAdj (wheelEnds m) (A.map ψ.toEmbedding) p1 p2 := fun p1 p2 =>
  ⟨fun ⟨_, hw, hp⟩ => by
    obtain ⟨w, hwA, rfl⟩ := mem_image.1 hw; exact ⟨ψ w, mem_map_of_mem _ hwA, c w ▸ hp⟩,
   fun ⟨_, hw, hp⟩ => by
    obtain ⟨w, hwA, rfl⟩ := mem_map.1 hw
    exact ⟨w.1, mem_image_of_mem _ hwA, by dsimp only; rwa [c w]⟩⟩
 exact ⟨fun hc p1 p2 => by
    have h := hc p1 p2; induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hs ihs => exact ihs.tail ((o _ _).1 hs),
  fun hc p1 p2 => by
    have h := hc p1 p2; induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hs ihs => exact ihs.tail ((o _ _).2 hs)⟩
private theorem gi {r : ℕ} (hr : 3 ≤ r) (i j : Fin r) :
  ((wheelMatroid r hr).cdMinor (true, j) (false, i)).bcCount = 2 ^ (r - 2) := by
 let M := wheelMatroid r hr
 let u : Bool × Fin r := (true, j); let e : Bool × Fin r := (false, i)
 have c : u ≠ e := fun h => Bool.noConfusion (mk.inj h).1
 have hu := q5 M (zl r hr) u
 have o : ¬ M.IsCocircuit {e} := fun h => by have := ka r hr {e} h; simp at this
 let U := univ.erase e; let K : Finset (Bool × Fin r) := {u}
 have l : K ⊆ U := singleton_subset_iff.2 (mem_erase.2 ⟨c, mem_univ u⟩)
 have h0 : (U \ K).card = 2 * (r - 1) := by
  rw [card_sdiff_of_subset l, card_erase_of_mem (mem_univ e), card_univ, qe, card_singleton]; omega
 have q : M.rk U = r := le_antisymm ((z6 M U).trans_eq (qa r hr)) (by
  have hm := zw M (show spokeEdges r ⊆ U from fun z hz => mem_erase.2
   ⟨fun h => by subst h; simp [spokeEdges, e] at hz, mem_univ z⟩)
  rw [(q3 M (spokeEdges r)).1 ⟨_, kb r hr, Subset.rfl⟩, jd] at hm; exact hm)
 let C : Finset U := univ.filter (·.1 ∈ K)
 have h3 : IsMatroidIso (M.cdMinor u e) ((M.restrict U).contract C) := ⟨{
  toFun := fun w => ⟨⟨w.1, mem_erase.2 ⟨w.2.2, mem_univ _⟩⟩,
   fun h => w.2.1 (mem_singleton.1 (mem_filter.1 h).2)⟩
  invFun := fun w => ⟨w.1.1, fun h => w.2 (mem_filter.2
   ⟨mem_univ _, mem_singleton.2 h⟩), ne_of_mem_erase w.1.2⟩
  left_inv := fun _ => Subtype.ext rfl
  right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }, fun A => by
  rw [qr M c hu o, ql hr U K l hu q]; exact Eq.to_iff (congrArg (· ∈ M.bases) (by
   ext z; symm; constructor
   · intro h; rcases mem_union.1 h with h1 | h2
     · obtain ⟨_, hm, rfl⟩ := mem_image.1 h1; obtain ⟨w, hw, rfl⟩ := mem_map.1 hm
       exact mem_insert_of_mem (mem_image_of_mem _ hw)
     · exact (mem_singleton.1 h2).symm ▸ mem_insert_self u _
   · intro h; rcases mem_insert.1 h with rfl | h2
     · exact mem_union_right _ (mem_singleton_self u)
     · obtain ⟨w, hw, rfl⟩ := mem_image.1 h2
       exact mem_union_left _ (mem_image.2 ⟨_, mem_map_of_mem _ hw, rfl⟩)))⟩
 have h5 : insert u ((rimEdges r).erase e) ∈ M.bases := (qh r hr _).2 ⟨by
   rw [card_insert_of_notMem fun h => by
        have := (mem_filter.1 (mem_erase.1 h).2).2; simp [u] at this,
     card_erase_of_mem (by simp [rimEdges, e]), qz]; omega,
   k6 none fun v => by
     have h6 : ReflTransGen (gAdj (wheelEnds r) (insert u ((rimEdges r).erase e)))
        none (some j) := .single ⟨u, mem_insert_self _ _, inl rfl⟩
     exact match v with
     | none => .refl
     | some k => h6.trans (cw (r := r) (by omega) i _ (fun t ht => mem_insert_of_mem (mem_erase.2
          ⟨fun h => ht (mk.inj h).2, by simp [rimEdges]⟩)) j k)⟩
 have hp : 0 < (M.cdMinor u e).bcCount := (zh _).2 ⟨univ.filter (·.1 ∈ spokeEdges r), mem_filter.2
   ⟨(qr M c hu o _).2 (by
       have heq : insert u ((univ.filter
          fun x : {z // z ≠ u ∧ z ≠ e} => x.1 ∈ spokeEdges r).image Subtype.val) =
          spokeEdges r := Finset.ext fun ⟨b, k⟩ => by
        cases b; · simp [spokeEdges, u, e]
        · by_cases h : k = j <;> simp [spokeEdges, u, e, h]
       exact heq.symm ▸ kb r hr),
    (qr M c hu o _).2 (by
       have heq : insert u ((univ \ univ.filter
          fun x : {z // z ≠ u ∧ z ≠ e} => x.1 ∈ spokeEdges r).image Subtype.val) =
          insert u ((rimEdges r).erase e) := Finset.ext fun ⟨b, k⟩ => by
        cases b; · by_cases h : k = i <;> simp [spokeEdges, rimEdges, u, e, h]
        · by_cases h : k = j <;> simp [spokeEdges, rimEdges, u, e, h]
       exact heq.symm ▸ h5)⟩⟩
 simpa [show r - 1 - 1 = r - 2 by omega] using ((qi h3).symm ▸
  j7 (r - 1) hr (by omega) (by omega) U K l hu
   (by simp [K]; omega) h0 q ⟨j, mem_singleton_self u⟩).resolve_left hp.ne'
private theorem fa (hr : 3 ≤ 3) :
  ((wheelMatroid 3 hr).cdMinor (false, ⟨0, by omega⟩) (true, ⟨0, by omega⟩)).bcCount = 2 := by
 let M := wheelMatroid 3 hr
 let e0 : Bool × Fin 3 := (false, ⟨0, by omega⟩); let f0 : Bool × Fin 3 := (true, ⟨0, by omega⟩)
 have q : e0 ≠ f0 := fun h => Bool.noConfusion (mk.inj h).1
 have t := q5 M (zl 3 hr) e0
 have c : ¬ M.IsCocircuit {f0} := fun h => by have := ka 3 hr _ h; simp at this
 have l := qc M (ka 3 hr) e0 f0
 let w1 : {z : Bool × Fin 3 // z ≠ e0 ∧ z ≠ f0} := ⟨(false, 1), by simp [e0], by simp [f0]⟩
 let w2 : {z : Bool × Fin 3 // z ≠ e0 ∧ z ≠ f0} := ⟨(false, 2), by simp [e0], by simp [f0]⟩
 have hw : w1 ≠ w2 := fun h => by have := congrArg (fun x => x.1.2.1) h; simp [w1, w2] at this
 have h3 := jf M q t l; rw [qa] at h3
 have h1 : ∀ w : {z : Bool × Fin 3 // z ≠ e0 ∧ z ≠ f0}, (M.cdMinor e0 f0).IsIndep {w} := fun w => by
  rw [ks M q t l, image_singleton]; by_contra hd; obtain ⟨C, hCs, hCc⟩ := zg M hd
  have := (zl 3 hr C hCc).trans ((card_le_card hCs).trans (card_insert_le _ _)); simp at this
 have h0 : (M.cdMinor e0 f0).IsCircuit {w1, w2} := ⟨fun hi => by
  rw [ks M q t l] at hi; refine k5 3 hr ((q6 M _).2 ⟨?_, (qz 3).trans (qa 3 hr).symm⟩)
  convert hi using 1; ext ⟨b, ⟨k, hk⟩⟩
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    cases b <;> simp [w1, w2, e0, rimEdges],
  fun z hz => by
         rcases mem_insert.1 hz with rfl | hz'
         · rw [erase_insert (by simp [hw])]; exact h1 w2
         · rw [mem_singleton.1 hz', pair_comm, erase_insert (by simp [hw.symm])]; exact h1 w1⟩
 let s1 : {z : Bool × Fin 3 // z ≠ e0 ∧ z ≠ f0} := ⟨(true, 1), by simp [e0], by simp [f0]⟩
 let s2 : {z : Bool × Fin 3 // z ≠ e0 ∧ z ≠ f0} := ⟨(true, 2), by simp [e0], by simp [f0]⟩
 let A : Finset {z : Bool × Fin 3 // z ≠ e0 ∧ z ≠ f0} := {w1, s1}
 have o : ∀ S : Finset (Bool × Fin 3), S.card = 3 → (∀ k : Fin 3,
    ReflTransGen (gAdj (wheelEnds 3) S) none (some k)) → S ∈ M.bases :=
  fun S hc h => (qh 3 hr S).2 ⟨hc, k6 none fun v =>
    match v with | none => .refl | some k => h k⟩
 have h5 : A ∈ (M.cdMinor e0 f0).baseCobase := mem_filter.2 ⟨(qr M q t c A).2 (o _ (by
     rw [card_insert_of_notMem (by simp), card_image_of_injective _ Subtype.val_injective,
      card_pair (fun h => Bool.noConfusion (congrArg (·.1.1) h))]) fun ⟨k, hk⟩ => by
     have r1 : ReflTransGen (gAdj (wheelEnds 3) (insert e0 (A.image Subtype.val))) none (some 1) :=
      .single ⟨s1.1, mem_insert_of_mem (mem_image_of_mem Subtype.val
       (mem_insert_of_mem (mem_singleton_self s1))), inl rfl⟩
     rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
     exacts [r1.tail ⟨e0, by simp, inr rfl⟩, r1, r1.tail ⟨w1.1, by simp [A, w1], inl rfl⟩]),
   (qr M q t c _).2 (o _ (by
     rw [card_insert_of_notMem (by simp), card_image_of_injective _ Subtype.val_injective,
      card_sdiff_of_subset (subset_univ A), card_univ,
      qp q, qe,
      card_pair (fun h => Bool.noConfusion (congrArg (·.1.1) h))]) fun ⟨k, hk⟩ => by
     have r2 : ReflTransGen (gAdj (wheelEnds 3) (insert e0 ((univ \ A).image Subtype.val))) none
       (some 2) :=
      .single ⟨s2.1, mem_insert_of_mem (mem_image_of_mem Subtype.val (mem_sdiff.2 ⟨mem_univ s2, by
        simp [A, Subtype.ext_iff, s2, w1, s1]⟩)), inl rfl⟩
     have r0 : ReflTransGen (gAdj (wheelEnds 3) (insert e0 ((univ \ A).image Subtype.val))) none
       (some 0) :=
      r2.tail ⟨w2.1, mem_insert_of_mem (mem_image_of_mem Subtype.val (mem_sdiff.2 ⟨mem_univ w2, by
        simp [A, Subtype.ext_iff, w2, w1, s1]⟩)), inl rfl⟩
     rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
     exacts [r0, r0.tail ⟨e0, by simp, inl rfl⟩, r2])⟩
 have h6 := kx (M.cdMinor e0 f0) (by omega) hw h0
 have hp : 0 < (M.cdMinor e0 f0).bcCount := (zh _).2 ⟨A, h5⟩
 have h7 : Fintype.card {u : {z : Bool × Fin 3 // z ≠ e0 ∧ z ≠ f0} // u ≠ w1 ∧ u ≠ w2} = 2 := by
  rw [qp hw, qp q, qe]
 have h2 : 0 < ((M.cdMinor e0 f0).cdMinor w1 w2).bcCount := by omega
 have := qj _ h2; exact h6.trans (by rw [j4 _ (by omega) h7 h2])
end

/-- Base-cobase count of the rank-`r` wheel matroid: `Δ(W_r) = 2^r - 2` for every `r ≥ 3`
(Ramirez Alfonsin and Stamate, Proposition 6.3(i)). -/
theorem wheel_bcCount (r : ℕ) (hr : 3 ≤ r) : (wheelMatroid r hr).bcCount = 2 ^ r - 2 := by
 induction r with
 | zero => omega
 | succ m ih =>
  let i0 : Fin (m + 1) := ⟨0, by omega⟩
  let i1 : Fin (m + 1) := q7 i0
  let e0 : Bool × Fin (m + 1) := (false, i0)
  let f0 : Bool × Fin (m + 1) := (true, i0)
  let f1 : Bool × Fin (m + 1) := (true, i1)
  have w : f0 ≠ f1 := fun h => k7 (r := m + 1) (by omega) i0 (mk.inj h).2.symm
  have q := gw (wheelMatroid (m + 1) hr) (by rw [qa]; omega) (zl _ hr) (ka _ hr)
    (show e0 ≠ f0 from fun h => Bool.noConfusion (mk.inj h).1) w
    (show f1 ≠ e0 from fun h => Bool.noConfusion (mk.inj h).1)
    (by rw [insert_comm e0 f0]; exact ((zo _ hr _).2 (inl ⟨i0, rfl⟩)).2)
  have h1' : ((wheelMatroid (m + 1) hr).cdMinor f0 e0).bcCount = 2 ^ (m - 1) := by
    simpa [show m + 1 - 2 = m - 1 by omega] using gi hr i0 i0
  have h2' : ((wheelMatroid (m + 1) hr).cdMinor f1 e0).bcCount = 2 ^ (m - 1) := by
    simpa [show m + 1 - 2 = m - 1 by omega] using gi hr i0 i1
  have c : ((wheelMatroid (m + 1) hr).cdMinor f0 f1).bcCount =
     ((wheelMatroid (m + 1) hr).cdMinor f0 e0).bcCount :=
    gu (wheelMatroid (m + 1) hr) (by rw [qa]; omega) (zl _ hr) (ka _ hr)
     w (show f1 ≠ e0 from fun h => Bool.noConfusion (mk.inj h).1)
     (show e0 ≠ f0 from fun h => Bool.noConfusion (mk.inj h).1)
     (by rw [p3s f0 f1 e0]; exact ((zo _ hr _).2 (inl ⟨i0, rfl⟩)).2)
  rw [q, c, h1', h2']; by_cases o : m = 2
  · subst o; rw [fa hr]; norm_num
  · have t : 3 ≤ m := by omega
    obtain ⟨ψ, _, hψ⟩ := j3 t; rw [qi ⟨ψ, hψ⟩, ih t]
    have : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by rw [show m + 1 = m - 1 + 2 by omega, pow_add]; ring
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by conv_lhs => rw [show m = m - 1 + 1 by omega, pow_succ']
    have : 1 ≤ 2 ^ (m - 1) := one_le_two_pow; omega

/-- Base-cobase count of the rank-`r` whirl matroid: `Δ(𝒲_r) = 2^r - 1` for every `r ≥ 3`
(Ramirez Alfonsin and Stamate, Proposition 6.3(ii)). -/
theorem whirl_bcCount (r : ℕ) (hr : 3 ≤ r) : (whirlMatroid r hr).bcCount = 2 ^ r - 1 := by
 rw [whirlMatroid, ct (wheelMatroid r hr) (rimEdges r)
  (by rw [qe]; omega) (rimEdges_card_eq_wheel_rank r hr)
  (k5 r hr) ((gk r).symm ▸ kb r hr)
  (rimEdges_circuit_hyperplane r hr), wheel_bcCount r hr]
 have : 2 ≤ 2 ^ r := le_trans (by norm_num : 2 ≤ 2 ^ 3) (pow_le_pow_right (by omega) hr)
 omega

/-! ## Section 5: Girth-Four and Cogirth-Four Block Matroids -/

section
variable {E : Type*} [DecidableEq E] [Fintype E]
private theorem fp (M : FinMatroid E) {r : ℕ} (hr : r = 4 ∨ r = 5) (hMr : M.rank = r)
   (hE : Fintype.card E = 2 * r) (hg : M.HasGirthFour) (hi : M.HasCogirthFour)
   (h5 : ∀ (x y : E), x ≠ y → 2 ^ (r - 1) - 2 ≤ (M.cdMinor x y).bcCount) :
   2 ^ r ≤ M.bcCount := by
 have hs : M.IsSimple := fun C hC => le_trans (by omega) (hg C hC)
 have hcs : M.IsCosimple := fun K hK => le_trans (by omega) (hi K hK)
 obtain ⟨y⟩ : Nonempty E := card_pos_iff.1 (by omega)
 let rem : E → Finset E := fun x => (univ.erase x).erase y
 have ug : ∀ {x : E}, x ≠ y → (rem x).card = 2 * r - 2 := fun {x} hxy => by
   rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, mem_univ y⟩),
     card_erase_of_mem (mem_univ x), card_univ, hE]; omega
 have w : ∀ {x : E} {A : Finset E}, A ⊆ rem x → x ∉ A ∧ y ∉ A := fun hAr =>
   ⟨fun h => (ne_of_mem_erase (mem_of_mem_erase (hAr h))) rfl,
    fun h => (ne_of_mem_erase (hAr h)) rfl⟩
 have c : ∀ {x : E} {A : Finset E}, x ≠ y → A ⊆ rem x →
     univ \ insert y A = insert x (rem x \ A) := fun {x A} hxy hAr => by
   obtain ⟨hxA, hyA⟩ := w hAr
   ext z; by_cases zx : z = x
   · subst zx; simp [hxy, hxA]
   · by_cases zy : z = y
     · subst zy; simp [rem, hxy.symm, hyA]
     · by_cases zA : z ∈ A <;> simp [rem, zx, zy, zA]
 have h6 : ∀ (N : FinMatroid E), N.rank = r → N.HasGirthFour → N.HasCogirthFour →
     (∀ x : E, x ≠ y → 2 ^ (r - 1) - 2 ≤ (N.cdMinor x y).bcCount) →
     let Py := N.baseCobase.filter (y ∈ ·)
     let Uf : Finset E → Finset E := fun B =>
       (univ \ B).filter (fun x => insert y ((univ \ B).erase x) ∈ N.bases)
     let Vf : Finset E → Finset E := fun B =>
       (univ \ B).filter (fun x => insert x (B.erase y) ∈ N.bases)
     (7 - r) * ((2 * r - 1) * (2 ^ r - 4)) ≤
       ∑ B ∈ Py, ((7 - r) * (2 * (Vf B).card - (Uf B ∩ Vf B).card) +
         (r - 3) * ((Vf B).card - (Uf B ∩ Vf B).card)) := by
   intro N uf u4 h8 h9 Py Uf Vf; have uh : N.IsSimple := fun C hC => le_trans (by omega) (u4 C hC)
   have hj : N.IsCosimple := fun K hK => le_trans (by omega) (h8 K hK)
   have u5 : ∀ B, (Vf B \ Uf B).card = (Vf B).card - (Uf B ∩ Vf B).card := fun B => by
     have := card_sdiff_add_card_inter (Vf B) (Uf B); rw [inter_comm] at this; omega
   let Q : Finset (E × Finset E) := (univ.erase y).biUnion fun x =>
     ((rem x).powerset.filter fun A =>
       insert x A ∈ N.bases ∧ insert x (rem x \ A) ∈ N.bases).image (x, ·)
   have o : ∀ x A, (x, A) ∈ Q ↔
       x ≠ y ∧ A ⊆ rem x ∧ insert x A ∈ N.bases ∧ insert x (rem x \ A) ∈ N.bases := fun x A => by
     simp only [Q, mem_biUnion, mem_erase, mem_univ, and_true,
       mem_image, mem_filter, mem_powerset, Prod.mk.injEq]
     exact ⟨fun ⟨_, h1, _, h2, rfl, rfl⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨x, h1, A, h2, rfl, rfl⟩⟩
   have h7 : (2 * r - 1) * (2 ^ r - 4) ≤ Q.card := by
     rw [card_biUnion fun x₁ _ x2 _ hne => disjoint_left.2 fun _ h1 h2 => by
       obtain ⟨_, _, rfl⟩ := mem_image.1 h1; obtain ⟨_, _, he⟩ := mem_image.1 h2
       exact hne (mk.inj he).1.symm]
     have hU : (univ.erase y).card = 2 * r - 1 := by
       rw [card_erase_of_mem (mem_univ y), card_univ, hE]
     rw [← hU, ← smul_eq_mul, ← sum_const]; refine sum_le_sum fun x hx => ?_
     have hxy := ne_of_mem_erase hx; rw [card_image_of_injective _ fun _ _ h => (mk.inj h).2]
     let Sx := (rem x).powerset.filter fun A => insert x A ∈ N.bases ∧ insert x (rem x \ A) ∈
       N.bases
     have h2 : 2 * N.cdMinorCount x y = Sx.card := j1 Sx (rem x \ ·) fun A hA => by
       obtain ⟨hAp, h1, h2'⟩ := mem_filter.1 hA
       have u6 := Finset.sdiff_sdiff_eq_self (mem_powerset.1 hAp)
       refine ⟨mem_filter.2 ⟨mem_powerset.2 sdiff_subset, h2', u6.symm ▸ h1⟩, u6, fun he => ?_⟩
       obtain ⟨z, hz⟩ := card_pos.1 (by rw [ug hxy]; omega)
       by_cases zA : z ∈ A
       · exact (mem_sdiff.1 (he ▸ zA)).2 zA
       · exact zA (he.symm ▸ mem_sdiff.2 ⟨hz, zA⟩)
     have hlb := (gd N hxy (by omega) (q5 N uh x) (qc N hj x y)) ▸ h9 x hxy
     change 2 ^ r - 4 ≤ Sx.card; rcases hr with rfl | rfl <;> norm_num at hlb ⊢ <;> omega
   let Qpos := Q.filter fun p => insert y p.2 ∈ N.bases ∨ insert y (rem p.1 \ p.2) ∈ N.bases
   let T0 := Q.filter fun p => ¬ (insert y p.2 ∈ N.bases ∨ insert y (rem p.1 \ p.2) ∈ N.bases)
   have ui : Qpos.card + T0.card = Q.card := card_filter_add_card_filter_not _
   let QL := Q.filter fun p => insert y (rem p.1 \ p.2) ∈ N.bases
   let QRo := Q.filter fun p => insert y p.2 ∈ N.bases ∧ insert y (rem p.1 \ p.2) ∉ N.bases
   have uj : Qpos.card = QL.card + QRo.card := by
     rw [← card_union_of_disjoint (disjoint_left.2 fun _ h1 h2 =>
       (mem_filter.1 h2).2.2 (mem_filter.1 h1).2)]
     congr 1; ext p; by_cases hL : insert y (rem p.1 \ p.2) ∈ N.bases <;> simp [Qpos, QL, QRo, hL]
   have uk : QL.card = ∑ B ∈ Py, (Vf B).card := by
     rw [← card_sigma]; refine card_bij (fun p _ => ⟨insert y (rem p.1 \ p.2), p.1⟩) ?_ ?_ ?_
     · rintro ⟨x, A⟩ hp; obtain ⟨hQ', hDy⟩ := mem_filter.1 hp
       obtain ⟨hxy, hAr, hAx, hDx⟩ := (o x A).1 hQ'
       have hc : univ \ insert y (rem x \ A) = insert x A := by
         rw [c hxy sdiff_subset, Finset.sdiff_sdiff_eq_self hAr]
       exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨hDy, hc ▸ hAx⟩, mem_insert_self y _⟩,
         mem_filter.2 ⟨hc ▸ mem_insert_self x A,
           by rwa [erase_insert (w sdiff_subset).2]⟩⟩
     · rintro ⟨x₁, A1⟩ h₁ ⟨x2, A2⟩ h₂ he
       obtain ⟨hB, hx⟩ := Sigma.mk.inj_iff.1 he; cases eq_of_heq hx
       have hA1 := ((o x₁ A1).mp (mem_filter.1 h₁).1).2.1
       have hA2 := ((o x₁ A2).mp (mem_filter.1 h₂).1).2.1
       refine Prod.ext rfl (Finset.ext fun z => ?_)
       by_cases zr : z ∈ rem x₁
       · have hz := Finset.ext_iff.1 hB z
         simp only [mem_insert, ne_of_mem_erase zr, false_or, mem_sdiff,
           zr, true_and] at hz; exact Decidable.not_iff_not.1 hz
       · exact iff_of_false (fun h => zr (hA1 h)) (fun h => zr (hA2 h))
     · rintro ⟨B, x⟩ hs'; obtain ⟨hBP, hxV⟩ := mem_sigma.1 hs'
       obtain ⟨hBbc, hyB⟩ := mem_filter.1 hBP; obtain ⟨hB, hB1⟩ := mem_filter.1 hBbc
       obtain ⟨hxB1, hDx⟩ := mem_filter.1 hxV
       have hxy : x ≠ y := fun h => (mem_sdiff.1 hxB1).2 (h ▸ hyB)
       let A := (univ \ B).erase x
       have hAr : A ⊆ rem x := fun z hz => mem_erase.2
         ⟨fun h => (mem_sdiff.1 (mem_of_mem_erase hz)).2 (h ▸ hyB),
          mem_erase.2 ⟨ne_of_mem_erase hz, mem_univ z⟩⟩
       have hre : rem x \ A = B.erase y := by
         ext z; by_cases zy : z = y; · subst zy; simp [rem]
         · by_cases zx : z = x; · subst zx; simp [rem, (mem_sdiff.1 hxB1).2]
           · by_cases zB : z ∈ B <;> simp [rem, A, zy, zx, zB]
       exact ⟨(x, A), mem_filter.2 ⟨(o x A).2 ⟨hxy, hAr,
         by rwa [insert_erase hxB1], by rwa [hre]⟩,
         by rwa [hre, insert_erase hyB]⟩, by simp [hre, insert_erase hyB]⟩
   have hl : QRo.card = ∑ B ∈ Py, ((Vf B).card - (Uf B ∩ Vf B).card) := by
     rw [← sum_congr rfl fun B _ => u5 B, ← card_sigma]
     refine card_bij (fun p _ => ⟨insert y p.2, p.1⟩) ?_ ?_ ?_
     · rintro ⟨x, A⟩ hp; obtain ⟨hQ', hAy, u0⟩ := mem_filter.1 hp
       obtain ⟨hxy, hAr, hAx, hDx⟩ := (o x A).1 hQ'; have hc := c hxy hAr
       exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨hAy, hc ▸ hDx⟩, mem_insert_self y A⟩,
         mem_sdiff.2 ⟨mem_filter.2 ⟨hc ▸ mem_insert_self x _,
           by rwa [erase_insert (w hAr).2]⟩, fun hU => u0 (by
             have := (mem_filter.1 hU).2; rwa [hc, erase_insert (w sdiff_subset).1] at this)⟩⟩
     · rintro ⟨x₁, A1⟩ h₁ ⟨x2, A2⟩ h₂ he
       obtain ⟨hB, hx⟩ := Sigma.mk.inj_iff.1 he; cases eq_of_heq hx; exact Prod.ext rfl (by
         rw [← erase_insert (w ((o x₁ A1).mp (mem_filter.1 h₁).1).2.1).2, hB,
           erase_insert (w ((o x₁ A2).mp (mem_filter.1 h₂).1).2.1).2])
     · rintro ⟨B, x⟩ hs'; obtain ⟨hBP, u3⟩ := mem_sigma.1 hs'
       obtain ⟨hBbc, hyB⟩ := mem_filter.1 hBP; obtain ⟨hB, hB1⟩ := mem_filter.1 hBbc
       obtain ⟨hxV, hxU⟩ := mem_sdiff.1 u3; obtain ⟨hxB1, hAx⟩ := mem_filter.1 hxV
       have hxy : x ≠ y := fun h => (mem_sdiff.1 hxB1).2 (h ▸ hyB)
       have hAr : B.erase y ⊆ rem x := fun z hz => mem_erase.2 ⟨ne_of_mem_erase hz, mem_erase.2
           ⟨fun h => (mem_sdiff.1 hxB1).2 (h ▸ mem_of_mem_erase hz), mem_univ z⟩⟩
       have hre : rem x \ B.erase y = (univ \ B).erase x := by
         ext z; by_cases zy : z = y; · subst zy; simp [rem, hyB]
         · by_cases zx : z = x; · subst zx; simp [rem]
           · by_cases zB : z ∈ B <;> simp [rem, zy, zx, zB]
       exact ⟨(x, B.erase y), mem_filter.2 ⟨(o x _).2 ⟨hxy, hAr, hAx,
         by rwa [hre, insert_erase hxB1]⟩, by rwa [insert_erase hyB],
         fun hDy => hxU (mem_filter.2 ⟨hxB1, by rwa [← hre]⟩)⟩,
         by simp [insert_erase hyB]⟩
   let Rel : Finset ((E × Finset E) × E) := T0.biUnion fun p =>
     ((rem p.1 \ p.2).filter fun u => insert u p.2 ∈ N.bases ∧
       insert p.1 (insert y ((rem p.1 \ p.2).erase u)) ∈ N.bases).image (p, ·)
   have hf : (7 - r) * T0.card ≤ Rel.card := by
     rw [card_biUnion fun p1 _ p2 _ hne => disjoint_left.2 fun _ h1 h2 => by
       obtain ⟨_, _, rfl⟩ := mem_image.1 h1; obtain ⟨_, _, he⟩ := mem_image.1 h2
       exact hne (mk.inj he).1.symm, mul_comm, ← smul_eq_mul, ← sum_const]
     refine sum_le_sum ?_
     rintro ⟨x, A⟩ hp; rw [card_image_of_injective _ fun _ _ h => (mk.inj h).2]
     obtain ⟨hQ', hnot⟩ := mem_filter.1 hp; obtain ⟨hxy, hAr, hAx, hDx⟩ := (o x A).1 hQ'
     obtain ⟨hxA, hyA⟩ := w hAr; let D := rem x \ A
     obtain ⟨hxD, hyD⟩ := w (sdiff_subset : D ⊆ rem x)
     have hm : y ∉ insert x D := fun h => (mem_insert.1 h).elim (hxy ∘ Eq.symm) hyD
     obtain ⟨C, hCc, hyC, hCs, hCi⟩ := jg N hDx hm; have ul : x ∉ C := fun h => hnot (inr (by
       simpa [erase_insert hxD] using (hCi x (mem_insert_self x D)).1 h))
     have u7 : C.erase y ⊆ D := fun u hu =>
       (mem_insert.1 ((mem_insert.1 (hCs (mem_of_mem_erase hu))).resolve_left
         (ne_of_mem_erase hu))).resolve_left fun h => ul (h ▸ mem_of_mem_erase hu)
     obtain ⟨K, hKc, hxK, hKs, hKi⟩ := cr N hAx (mem_insert_self x A)
     have un : y ∉ K := fun h => hnot (inl (by
       have := (hKi y (mem_sdiff.2 ⟨mem_univ y, by simp [hxy.symm, hyA]⟩)).1 h
       rwa [erase_insert hxA] at this))
     have uo : K.erase x ⊆ D := fun u hu => by
       have hux := ne_of_mem_erase hu; have um := mem_of_mem_erase hu
       exact mem_sdiff.2 ⟨mem_erase.2 ⟨fun h => un (h ▸ um),
         mem_erase.2 ⟨hux, mem_univ u⟩⟩, fun hA =>
           (mem_sdiff.1 ((mem_insert.1 (hKs um)).resolve_left hux)).2 (mem_insert_of_mem hA)⟩
     have hn : C.erase y ∩ K.erase x ⊆ D.filter fun u =>
         insert u A ∈ N.bases ∧ insert x (insert y (D.erase u)) ∈ N.bases := fun u hu => by
       obtain ⟨uC, uK⟩ := mem_inter.1 hu; have uD := u7 uC; have ux := ne_of_mem_erase uK
       have u8 := (hKi u (mem_sdiff.2 ⟨mem_univ u,
         fun h => (mem_insert.1 h).elim ux (mem_sdiff.1 uD).2⟩)).1 (mem_of_mem_erase uK)
       rw [erase_insert hxA] at u8
       have u9 := (hCi u (mem_insert_of_mem uD)).1 (mem_of_mem_erase uC)
       rw [erase_insert_of_ne ux.symm, insert_comm y x] at u9; exact mem_filter.2 ⟨uD, u8, u9⟩
     have hcu := card_union_add_card_inter (C.erase y) (K.erase x)
     have hule := card_le_card (union_subset u7 uo); have ho := card_le_card hn
     have ut : 4 ≤ r := by rcases hr with rfl | rfl <;> omega
     have uu : D.card = r - 1 := by
       have hc : (insert x D).card = r := (q4 N hDx).trans uf
       rw [card_insert_of_notMem hxD] at hc; change D.card + 1 = r at hc; omega
     have gc : 4 ≤ C.card := u4 C hCc; have kc : 4 ≤ K.card := h8 K hKc
     have uv := card_erase_add_one hyC; have uw := card_erase_add_one hxK
     have uy := card_union_add_card_inter (C.erase y) (K.erase x)
     exact le_trans (by omega : 7 - r ≤ (C.erase y ∩ K.erase x).card) ho
   have hh : Rel.card ≤ ∑ B ∈ Py, (r - 3) * ((Vf B).card - (Uf B ∩ Vf B).card) := by
     let Tgt : Finset (Sigma fun _ : Finset E => E × E) := Py.sigma fun B =>
       (Vf B \ Uf B).biUnion fun u =>
         ((B.erase y).filter fun x => insert u (B.erase x) ∉ N.bases).image (u, ·)
     refine (card_le_card_of_injOn (s := Rel) (t := Tgt)
       (fun q => ⟨insert q.1.1 (insert y ((rem q.1.1 \ q.1.2).erase q.2)), (q.2, q.1.1)⟩)
       ?_ ?_).trans ?_
     · rintro ⟨⟨x, A⟩, u⟩ hq
       obtain ⟨p, hpT, hq'⟩ := mem_biUnion.1 hq; obtain ⟨u', hu', he⟩ := mem_image.1 hq'
       cases (mk.inj he).1; cases (mk.inj he).2
       obtain ⟨huD, hAu, hB⟩ := mem_filter.1 hu'; obtain ⟨hQ', hnot⟩ := mem_filter.1 hpT
       obtain ⟨hxy, hAr, _, hDx⟩ := (o x A).1 hQ'; obtain ⟨hxA, hyA⟩ := w hAr; let D := rem x \ A
       obtain ⟨hxD, hyD⟩ := w (sdiff_subset : D ⊆ rem x)
       have hux := ne_of_mem_erase (mem_of_mem_erase (mem_sdiff.1 huD).1)
       have up := ne_of_mem_erase (mem_sdiff.1 huD).1; have ua := (mem_sdiff.1 huD).2
       let B := insert x (insert y (D.erase u))
       have hc : univ \ B = insert u A := by
         ext z; by_cases zu : z = u; · subst zu; simp [B, hux, up, ua]
         · by_cases zx : z = x; · subst zx; simp [B, zu, hxA]
           · by_cases zy : z = y; · subst zy; simp [B, zu, hyA]
             · by_cases zA : z ∈ A <;> simp [B, D, rem, zu, zx, zy, zA]
       have uq : insert u (B.erase y) = insert x D := by
         dsimp only [B]; rw [erase_insert_of_ne hxy, erase_insert fun h => hyD (mem_of_mem_erase h),
           insert_comm u x, insert_erase huD]
       have ur : insert u (B.erase x) = insert y D := by
         rw [erase_insert fun h => (mem_insert.1 h).elim hxy fun h' => hxD (mem_of_mem_erase h'),
           insert_comm u y, insert_erase huD]
       exact mem_sigma.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨hB, hc ▸ hAu⟩,
         mem_insert_of_mem (mem_insert_self y _)⟩, mem_biUnion.2
         ⟨u, mem_sdiff.2 ⟨mem_filter.2 ⟨hc ▸ mem_insert_self u A, uq ▸ hDx⟩, fun hU => hnot (inl (by
             have := (mem_filter.1 hU).2; rwa [hc, erase_insert ua] at this))⟩,
          mem_image.2 ⟨x, mem_filter.2 ⟨mem_erase.2 ⟨hxy, mem_insert_self x _⟩,
             fun h => hnot (inr (ur ▸ h))⟩, rfl⟩⟩⟩
     · rintro ⟨⟨x₁, A1⟩, u1⟩ h₁ ⟨⟨x2, A2⟩, u2⟩ h₂ he
       obtain ⟨hB, hp⟩ := Sigma.mk.inj_iff.1 he; obtain ⟨rfl, rfl⟩ := mk.inj (eq_of_heq hp)
       have ub : ∀ A, ((x₁, A), u1) ∈ Rel → A ⊆ rem x₁ ∧ u1 ∉ A := fun A h => by
         obtain ⟨p, hpT, h'⟩ := mem_biUnion.1 h; obtain ⟨_, hu', he'⟩ := mem_image.1 h'
         cases (mk.inj he').1; cases (mk.inj he').2
         exact ⟨((o x₁ A).1 (mem_filter.1 hpT).1).2.1, (mem_sdiff.1 (mem_filter.1 hu').1).2⟩
       obtain ⟨hA1, hu1⟩ := ub A1 h₁; obtain ⟨hA2, hu2⟩ := ub A2 h₂
       refine Prod.ext (Prod.ext rfl (Finset.ext fun z => ?_)) rfl
       by_cases zu : z = u1; · subst zu; exact iff_of_false hu1 hu2
       · by_cases zr : z ∈ rem x₁
         · have hz := Finset.ext_iff.1 hB z
           simp only [mem_insert, ne_of_mem_erase (mem_of_mem_erase zr),
             ne_of_mem_erase zr, false_or, mem_erase,
             mem_sdiff, zr, true_and] at hz
           exact Decidable.not_iff_not.1 ((and_iff_right zu).symm.trans (hz.trans (and_iff_right
             zu)))
         · exact iff_of_false (fun h => zr (hA1 h)) (fun h => zr (hA2 h))
     · rw [card_sigma]; refine sum_le_sum fun B hBP => ?_
       obtain ⟨hBbc, hyB⟩ := mem_filter.1 hBP; have hB := (mem_filter.1 hBbc).1
       have uz : (B.erase y).card = r - 1 := by
         have := card_erase_add_one hyB; rw [q4 N hB, uf] at this; omega
       rw [← u5 B, mul_comm, ← smul_eq_mul, ← sum_const]
       refine Finset.card_biUnion_le.trans (sum_le_sum fun u hu => ?_)
       rw [card_image_of_injective _ fun _ _ h => (mk.inj h).2]
       obtain ⟨C, hCc, huC, hCs, hCi⟩ := jg N hB (mem_sdiff.1 (mem_filter.1 (mem_sdiff.1 hu).1).1).2
       have hle := card_le_card (s := (C.erase u).erase y)
         (t := (B.erase y).filter fun x => insert u (B.erase x) ∈ N.bases) fun x hx => by
           have ht := mem_of_mem_erase hx
           have xB := (mem_insert.1 (hCs (mem_of_mem_erase ht))).resolve_left (ne_of_mem_erase ht)
           exact mem_filter.2 ⟨mem_erase.2 ⟨ne_of_mem_erase hx, xB⟩,
             (hCi x xB).1 (mem_of_mem_erase ht)⟩
       have h2 : 2 ≤ ((C.erase u).erase y).card := by
         have := u4 C hCc; have := card_erase_add_one huC; by_cases hy' : y ∈ C.erase u
         · have := card_erase_add_one hy'; omega
         · rw [erase_eq_of_notMem hy']; omega
       have := card_filter_add_card_filter_not (s := B.erase y)
         (fun x => insert u (B.erase x) ∈ N.bases); omega
   have us : ∑ B ∈ Py, (7 - r) * (2 * (Vf B).card - (Uf B ∩ Vf B).card) = (7 - r) * Qpos.card := by
     rw [uj, uk, hl, ← sum_add_distrib, mul_sum]
     refine sum_congr rfl fun B _ => congrArg ((7 - r) * ·) ?_
     have := card_le_card (inter_subset_right (s₁ := Uf B) (s₂ := Vf B)); omega
   rw [sum_add_distrib, us]; have := Nat.mul_le_mul_left (7 - r) h7
   have : (7 - r) * Q.card = (7 - r) * Qpos.card + (7 - r) * T0.card := by rw [← ui, mul_add]
   omega
 have l : ∀ x : E, x ≠ y → 2 ^ (r - 1) - 2 ≤ (M.dual.cdMinor x y).bcCount := fun x hxy => by
   let sw : {z : E // z ≠ x ∧ z ≠ y} ≃ {z : E // z ≠ y ∧ z ≠ x} :=
     subtypeEquivRight fun _ => and_comm
   have hv : IsMatroidIso (M.dual.cdMinor x y) (M.cdMinor y x).dual := ⟨sw, fun B => by
     have h := (kf M hxy.symm (q5 M hs y) (qc M hcs y x) (q5 M.dual hcs x)
       (qc M.dual (zj M hs) x y) (B.map sw.toEmbedding)).symm
     convert h using 2; ext z; simp only [sw, mem_map_equiv]; rfl⟩
   rw [qi hv, ki]; exact h5 y x hxy.symm
 have h1 := h6 M hMr hg hi fun x hxy => h5 x y hxy
 have h2 := h6 M.dual (by rw [gx, hE, hMr]; omega) hi (cz M hg) l
 have hw : M.dual.baseCobase = M.baseCobase := by
   ext B; simp only [FinMatroid.baseCobase, mem_filter, q9,
     Finset.sdiff_sdiff_eq_self (subset_univ B), and_comm]
 let Py := M.baseCobase.filter (y ∈ ·)
 let Uf : Finset E → Finset E := fun B =>
   (univ \ B).filter fun x => insert y ((univ \ B).erase x) ∈ M.bases
 let Vf : Finset E → Finset E := fun B => (univ \ B).filter fun x => insert x (B.erase y) ∈ M.bases
 have h0 : ∀ B ∈ Py, ∀ x ∈ univ \ B, univ \ insert x (B.erase y) = insert y ((univ \ B).erase x) :=
   fun B hBP x hx => by
     have hyB := (mem_filter.1 hBP).2; have uc := (mem_sdiff.1 hx).2
     ext z; by_cases zx : z = x; · subst zx; simp [uc, show z ≠ y from fun h => uc (h ▸ hyB)]
     · by_cases zy : z = y; · subst zy; simp [hyB, zx]
       · simp [zx, zy]
 have h2' : (7 - r) * ((2 * r - 1) * (2 ^ r - 4)) ≤
     ∑ B ∈ Py, ((7 - r) * (2 * (Uf B).card - (Uf B ∩ Vf B).card) +
       (r - 3) * ((Uf B).card - (Uf B ∩ Vf B).card)) := h2.trans_eq (by
   dsimp only; rw [hw]; refine sum_congr rfl fun B hB => ?_
   have ha : (univ \ B).filter (fun x => insert x (B.erase y) ∈ M.dual.bases) = Uf B :=
     Finset.filter_congr fun x hx => by rw [q9, h0 B hB x hx]
   have hb : (univ \ B).filter (fun x => insert y ((univ \ B).erase x) ∈ M.dual.bases) = Vf B :=
     Finset.filter_congr fun x hx => by
       rw [q9, ← h0 B hB x hx, Finset.sdiff_sdiff_eq_self (subset_univ _)]
   rw [ha, hb, inter_comm])
 have h3 := add_le_add h1 h2'; rw [← sum_add_distrib] at h3
 have ud : ∀ B ∈ Py, (Uf B).card ≤ r ∧ (Vf B).card ≤ r ∧ 1 ≤ (Uf B ∩ Vf B).card ∧
     (Uf B).card + (Vf B).card ≤ r + (Uf B ∩ Vf B).card ∧
     (Uf B ∩ Vf B).card ≤ (Uf B).card ∧ (Uf B ∩ Vf B).card ≤ (Vf B).card := fun B hBP => by
   obtain ⟨hBbc, hyB⟩ := mem_filter.1 hBP; obtain ⟨hB, hB1⟩ := mem_filter.1 hBbc
   have hy : (univ \ B).card = r := (q4 M hB1).trans hMr
   obtain ⟨x, hx, b1, b2⟩ := pa1 M hB1 hB (mem_sdiff.2 ⟨hyB, fun h => (mem_sdiff.1 h).2 hyB⟩)
   have x1 := (mem_sdiff.1 hx).1; have hcu := card_union_add_card_inter (Uf B) (Vf B)
   have hule : (Uf B ∪ Vf B).card ≤ r := hy ▸ card_le_card
     (union_subset (filter_subset _ _) (filter_subset _ _))
   exact ⟨hy ▸ Finset.card_filter_le _ _, hy ▸ Finset.card_filter_le _ _,
     card_pos.2 ⟨x, mem_inter.2 ⟨mem_filter.2 ⟨x1, b1⟩, mem_filter.2 ⟨x1, b2⟩⟩⟩, by omega,
     card_le_card inter_subset_left, card_le_card inter_subset_right⟩
 have ue : Py.card = M.bcCount := (jv M y).symm; rcases hr with rfl | rfl
 · have hle := h3.trans ((sum_le_sum (s := Py) (g := fun _ => 27) fun B hB => by
     obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ud B hB
     dsimp only; generalize (Uf B).card = cu, (Vf B).card = cv,
       (Uf B ∩ Vf B).card = ci at a1 a2 a3 a4 a5 a6 ⊢; omega).trans_eq
     (by rw [sum_const, smul_eq_mul, ue, mul_comm]))
   norm_num at hle ⊢; omega
 · have hle := h3.trans ((sum_le_sum (s := Py) (g := fun _ => 28) fun B hB => by
     obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ud B hB
     dsimp only; generalize (Uf B).card = cu, (Vf B).card = cv,
       (Uf B ∩ Vf B).card = ci at a1 a2 a3 a4 a5 a6 ⊢; omega).trans_eq
     (by rw [sum_const, smul_eq_mul, ue, mul_comm]))
   norm_num at hle ⊢; omega
private def j5 (s : ℕ) (hs : 3 ≤ s) (N : FinMatroid E) : Prop :=
 IsMatroidIso N (wheelMatroid s hs) ∨ IsMatroidIso N (whirlMatroid s hs)
private theorem gs {s : ℕ} (hs : 4 ≤ s) {N : FinMatroid E} (hN : j5 s (by omega) N) :
   ∃ φ : Bool × Fin s ≃ E, (∀ C : Finset E, (C.card = 3 ∧ N.IsCircuit C) ↔
     ∃ i : Fin s, C = (z9 s i).map φ.toEmbedding) ∧
    (∀ K : Finset E, (K.card = 3 ∧ N.IsCocircuit K) ↔
     ∃ i : Fin s, K = (qo s i).map φ.toEmbedding) := by
 have q : 3 ≤ s := by omega
 have w : ∀ (ψ : E ≃ Bool × Fin s) (F : Fin s → Finset (Bool × Fin s)) (C : Finset E),
    (∃ i, C.map ψ.toEmbedding = F i) ↔ ∃ i, C = (F i).map ψ.symm.toEmbedding :=
   fun ψ F C => exists_congr fun i =>
    ⟨fun h => by rw [← h]; ext z; simp, fun h => by subst h; ext z; simp⟩
 have hd : ∀ (W : FinMatroid (Bool × Fin s)) (ψ : E ≃ Bool × Fin s),
    (∀ B, B ∈ N.bases ↔ B.map ψ.toEmbedding ∈ W.bases) →
    ∀ K, N.IsCocircuit K ↔ W.IsCocircuit (K.map ψ.toEmbedding) := fun W ψ hψ =>
   k3 ψ fun B => by
    rw [q9, q9, hψ, gq]
 rcases hN with ⟨ψ, hψ⟩ | ⟨ψ, hψ⟩
 · exact ⟨ψ.symm, fun C => by
     rw [k3 ψ hψ C, ← card_map ψ.toEmbedding, zo s q, or_iff_left fun h => by omega, w],
    fun K => by
     rw [hd _ ψ hψ K, ← card_map ψ.toEmbedding, ja s q, or_iff_left fun h => by omega, w]⟩
 · exact ⟨ψ.symm, fun C => by
     rw [k3 ψ hψ C, ← card_map ψ.toEmbedding, zf s q, w],
    fun K => by
     rw [hd _ ψ hψ K, ← card_map ψ.toEmbedding, km s q, w]⟩
private theorem jx
   (M : FinMatroid E) {s : ℕ} (hs : 5 ≤ s) (hg : M.HasGirthFour) (u3 : M.HasCogirthFour)
   {x y : E} (hxy : x ≠ y) (φ : Bool × Fin s ≃ {z : E // z ≠ x ∧ z ≠ y})
   (u4 : ∀ i : Fin s, (M.cdMinor x y).IsCircuit ((z9 s i).map φ.toEmbedding))
   (hi : ∀ i : Fin s, (M.cdMinor x y).IsCocircuit ((qo s i).map φ.toEmbedding)) :
   ¬ j5 s (by omega) (M.cdMinor (φ (true, ⟨0, by omega⟩)).1 (φ (true, ⟨1, by omega⟩)).1) := by
 have hj : M.IsSimple := fun C hC => le_trans (by omega) (hg C hC)
 have h7 : M.IsCosimple := fun K hK => le_trans (by omega) (u3 K hK)
 let e : Fin s → E := fun i => (φ (false, i)).1
 let f : Fin s → E := fun i => (φ (true, i)).1
 have h8 : ∀ {i j : Fin s}, e i = e j → i.1 = j.1 := fun h =>
   congrArg Fin.val (mk.inj (φ.injective (Subtype.ext h))).2
 have t : ∀ {i j : Fin s}, f i = f j → i.1 = j.1 := fun h =>
   congrArg Fin.val (mk.inj (φ.injective (Subtype.ext h))).2
 have o : ∀ i j, e i ≠ f j := fun i j h =>
   Bool.false_ne_true (mk.inj (φ.injective (Subtype.ext h))).1
 have hl : ∀ i, e i ≠ x ∧ e i ≠ y := fun i => (φ (false, i)).2
 have hn : ∀ i, f i ≠ x ∧ f i ≠ y := fun i => (φ (true, i)).2
 have h9 : ∀ {u v : E} (huv : u ≠ v) {C : Finset {z : E // z ≠ u ∧ z ≠ v}},
     C.card = 3 → (M.cdMinor u v).IsCircuit C → M.IsCircuit (insert u (C.image Subtype.val)) :=
   fun {u v} huv {C} hc hC => (je M huv (q5 M hj u) (qc M h7 u v) hC).resolve_left fun h3 => by
       have := hg _ h3; rw [card_image_of_injective _ Subtype.val_injective, hc] at this; omega
 have l : ∀ {u v : E} (huv : u ≠ v) {K : Finset {z : E // z ≠ u ∧ z ≠ v}},
     K.card = 3 → (M.cdMinor u v).IsCocircuit K → M.IsCocircuit (insert v (K.image Subtype.val)) :=
   fun {u v} huv {K} hc hK => (jq M huv (q5 M hj u) (qc M h7 u v) (q5 M.dual h7 v)
     (qc M.dual (zj M hj) v u) hK).resolve_left fun h3 => by
       have := u3 _ h3; rw [card_image_of_injective _ Subtype.val_injective, hc] at this; omega
 have u5 : ∀ i : Fin s, M.IsCircuit {x, f i, e i, f (q7 i)} := fun i => by
   convert h9 hxy ((card_map _).trans (ji s (by omega) i)) (u4 i) using 1
   ext z; simp [z9, e, f]
 have hq : ∀ i : Fin s, M.IsCocircuit {y, e (qw i), f i, e i} := fun i => by
   convert l hxy ((card_map _).trans (fg s (by omega) i)) (hi i) using 1; ext z; simp [qo, e, f]
 have u0 : ∀ {z a1 a2 a3 b1 b2 b3 : E},
     M.IsCircuit {z, a1, a2, a3} → M.IsCocircuit {z, b1, b2, b3} →
     (∀ u ∈ ({a1, a2, a3} : Finset E), u ∉ ({b1, b2, b3} : Finset E)) → False :=
   fun {z a1 a2 a3 b1 b2 b3} hC hK hy => kj M hC hK (by
     rw [show ({z, a1, a2, a3} : Finset E) ∩ {z, b1, b2, b3} = {z} from
       eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨mem_insert_self _ _, mem_insert_self _ _⟩,
          fun w hw => by
           obtain ⟨w1, w2⟩ := mem_inter.1 hw; rcases mem_insert.1 w1 with rfl | h1; · rfl
           rcases mem_insert.1 w2 with rfl | h2; · rfl
           exact (hy w h1 h2).elim⟩, card_singleton])
 let i0 : Fin s := ⟨0, by omega⟩; let i1 : Fin s := ⟨1, by omega⟩
 let i2 : Fin s := ⟨2, by omega⟩; let i3 : Fin s := ⟨3, by omega⟩; let i4 : Fin s := ⟨4, by omega⟩
 have u9 : ∀ {a b : Fin s}, a.1 = b.1 + 1 → qw a = b := fun {a b} h =>
   Fin.ext (by simp [qw, h, mod_eq_of_lt b.2])
 have ua : ∀ {a b : Fin s}, b.1 = a.1 + 1 → q7 a = b := fun {a b} h =>
   Fin.ext (by simp [q7, ← h, mod_eq_of_lt b.2])
 have hb : f i0 ≠ f i1 := fun h => by have := t h; dsimp [i0, i1, i2, i3, i4] at this; omega
 intro um; let N1 := M.cdMinor (f i0) (f i1)
 obtain ⟨ψ, hψ_tri, hψ_triad⟩ := gs (by omega : 4 ≤ s) um
 let wy : {z : E // z ≠ f i0 ∧ z ≠ f i1} := ⟨y, (hn i0).2.symm, (hn i1).2.symm⟩
 let h6 : {z : E // z ≠ f i0 ∧ z ≠ f i1} := ⟨e i0, o i0 i0, o i0 i1⟩
 let ho : {z : E // z ≠ f i0 ∧ z ≠ f i1} := ⟨e i1, o i1 i0, o i1 i1⟩
 have ht : ({wy, h6, ho} : Finset _).card = 3 := by
   rw [card_insert_of_notMem (by
       simp [Subtype.ext_iff, wy, h6, ho, (hl i0).2.symm, (hl i1).2.symm]),
     card_insert_of_notMem (by
       simp only [mem_singleton, Subtype.ext_iff]; exact fun h => by have := h8 h; dsimp [i0, i1,
                                                                      i2, i3, i4] at this; omega),
     card_singleton]
 have uf : N1.IsCocircuit {wy, h6, ho} := by
   refine qq (j8 M hj u3 hb) ht ?_
   rintro ⟨Bd, hBd, hsub⟩
   have hm := (qg M.dual hb.symm (q5 M.dual h7 _) (qc M.dual (zj M hj) _ _) _).1 ((kf M hb
       (q5 M hj _) (qc M h7 _ _)
       (q5 M.dual h7 _) (qc M.dual (zj M hj) _ _)
       Bd).1 hBd)
   have u6 := u9 (a := i1) (b := i0) rfl ▸ hq i1; refine u6.1 ⟨_, hm, fun z hz => ?_⟩
   have hw : ∀ w ∈ ({wy, h6, ho} : Finset _), w.1 ∈ insert (f i1)
       ((Bd.map (subtypeEquivRight fun _ => and_comm).toEmbedding).image Subtype.val) :=
     fun w h => mem_insert_of_mem (mem_image.2
       ⟨⟨w.1, w.2.2, w.2.1⟩, mem_map_of_mem _ (hsub h), rfl⟩)
   simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl
   exacts [hw wy (by simp), hw h6 (by simp), mem_insert_self _ _, hw ho (by simp)]
 obtain ⟨k, hk⟩ := (hψ_triad {wy, h6, ho}).mp ⟨ht, uf⟩; have hwy : ψ.symm wy ∈ qo s k := by
   obtain ⟨a, ha, he⟩ := mem_map.1 (hk ▸ mem_insert_self wy _); simpa [← he] using ha
 have c : ∀ (k' : Fin s) (u1 u2 : Bool × Fin s),
     qo s k' = {ψ.symm wy, u1, u2} → u1 ∉ qo s k → u2 ∉ qo s k → False := by
   intro k' u1 u2 un ud ue; let T2 := (qo s k').map ψ.toEmbedding
   let p := (ψ u1).1; let q := (ψ u2).1
   have hf : ∀ {u : Bool × Fin s}, u ∉ qo s k → (ψ u).1 ≠ f i0 ∧ (ψ u).1 ≠ e i0 := fun {u} hu =>
     ⟨(ψ u).2.1, fun h => hu (by
       have hm : ψ u ∈ (qo s k).map ψ.toEmbedding :=
         hk ▸ (show ψ u = h6 from Subtype.ext h) ▸ by simp
       simpa using hm)⟩
   have u7 : M.IsCocircuit {f i1, p, q, y} := by
     have h0 := l hb ((card_map _).trans (fg s (by omega) k')) (((hψ_triad T2).2 ⟨k', rfl⟩).2)
     have he : insert (f i1) (T2.image Subtype.val) = {f i1, p, q, y} := by
       have ug : T2 = {ψ u1, ψ u2, wy} := by
         change (qo s k').map ψ.toEmbedding = _; rw [un]
         simp only [map_insert, map_singleton, coe_toEmbedding]
         rw [ψ.apply_symm_apply]; exact p3c wy (ψ u1) (ψ u2)
       rw [ug, image_insert, image_insert, image_singleton]
     rwa [he] at h0
   have hv : p = x ∨ q = x := by
     by_contra hno; have uh : M.IsCircuit {f i1, x, f i0, e i0} := by
       have ui : ({f i1, x, f i0, e i0} : Finset E) = {x, f i0, e i0, f i1} := by
         rw [insert_comm (f i1) x, insert_comm (f i1) (f i0), pair_comm (f i1) (e i0)]
       exact ui.symm ▸ ua (a := i0) (b := i1) rfl ▸ u5 i0
     refine u0 uh u7 fun w hw1 hw2 => ?_
     simp only [mem_insert, mem_singleton] at hw1 hw2
     rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h
     exacts [hno (inl h.symm), hno (inr h.symm), hxy h,
       (hf ud).1 h.symm, (hf ue).1 h.symm, (hn i0).2 h,
       (hf ud).2 h.symm, (hf ue).2 h.symm, (hl i0).2 h]
   have hh : ∀ r' : E, M.IsCocircuit {x, f i1, r', y} → False := fun r' uc => by
     have hmem : ∀ (j j' : Fin s), j'.1 = j.1 + 1 → 1 < j.1 →
         r' ∈ ({f j, e j, f j'} : Finset E) := fun j j' hjj hj1 => by
       by_contra hno; refine u0 (ua hjj ▸ u5 j) uc fun w hw1 hw2 => ?_
       simp only [mem_insert, mem_singleton] at hw1 hw2 hno
       rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h
       exacts [by have := t h; dsimp [i1] at this; omega, hno (inl h.symm), (hn j).2 h,
         o j i1 h, hno (inr (inl h.symm)), (hl j).2 h,
         by have := t h; dsimp [i1] at this; omega, hno (inr (inr h.symm)), (hn j').2 h]
     have m2 : r' = f i2 ∨ r' = e i2 ∨ r' = f i3 := by
       simpa only [mem_insert, mem_singleton] using hmem i2 i3 rfl (by simp [i2])
     have m3 : r' = f i3 ∨ r' = e i3 ∨ r' = f i4 := by
       simpa only [mem_insert, mem_singleton] using hmem i3 i4 rfl (by simp [i3])
     have uj : r' = f i3 := by
       rcases m2 with rfl | rfl | rfl
       · rcases m3 with h | h | h
         exacts [by have := t h; dsimp [i0, i1, i2, i3, i4] at this; omega, (o i3 i2 h.symm).elim,
                     by have := t h; dsimp [i0, i1, i2, i3, i4] at this; omega]
       · rcases m3 with h | h | h
         exacts [(o i2 i3 h).elim, by have := h8 h; dsimp [i0, i1, i2, i3, i4] at this; omega, (o i2
                                       i4 h).elim]
       · rfl
     subst uj; have ub : (q7 i4).1 ≠ 1 ∧ (q7 i4).1 ≠ 3 := by
       dsimp only [q7, i4]; by_cases h5 : s = 5; · subst h5; omega
       · rw [mod_eq_of_lt (by omega : 5 < s)]; omega
     refine u0 (u5 i4) uc fun w hw1 hw2 => ?_
     simp only [mem_insert, mem_singleton] at hw1 hw2
     rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h
     exacts [by have := t h; dsimp [i1, i4] at this; omega,
       by have := t h; dsimp [i3, i4] at this; omega, (hn i4).2 h,
       o i4 i1 h, o i4 i3 h, (hl i4).2 h,
       ub.1 (t h), ub.2 (t h), (hn _).2 h]
   rcases hv with hxp | hxq
   · exact hh q (insert_comm (f i1) x {q, y} ▸ hxp ▸ u7)
   · exact hh p (by
       have h' : M.IsCocircuit {f i1, p, x, y} := hxq ▸ u7
       rwa [insert_comm p x, insert_comm (f i1) x] at h')
 simp only [qo, mem_insert, mem_singleton] at hwy; rcases hwy with hc | hc | hc
 · refine c (qw k) (false, qw (qw k)) (true, qw k)
     (by rw [hc]; exact (p3c _ _ _).trans (p3c _ _ _)) ?_
     (by simp [qo, jr (r := s) (by omega) k])
   simp only [qo, mem_insert, mem_singleton, Prod.mk.injEq, reduceCtorEq,
     false_and, true_and, false_or, not_or]
   exact ⟨jr (r := s) (by omega) _, fun h => gf (r := s) (by omega) k
     ((zq (r := s) (by omega) _).symm.trans (congrArg q7 h)).symm⟩
 · have hwy' : ψ (true, k) = wy := by rw [← hc, ψ.apply_symm_apply]
   obtain ⟨a, ha, he⟩ := mem_map.1 (hk ▸ mem_insert_of_mem (mem_insert_self h6 _))
   simp only [qo, mem_insert, mem_singleton] at ha
   obtain ⟨wg, hwg, hT1⟩ : ∃ wg, wg ∉ ({wy, h6, ho} : Finset _) ∧ N1.IsCircuit {wy, h6, wg} := by
     rcases ha with rfl | rfl | rfl
     · refine ⟨ψ (true, qw k), fun hm => ?_, ?_⟩
       · rw [hk, mem_map_equiv] at hm
         simp [qo, jr (r := s) (by omega) k] at hm
       · convert ((hψ_tri _).2 ⟨qw k, rfl⟩).2 using 1
         rw [← hwy', ← he]; ext z
         simp only [z9, zq (r := s) (by omega) k, mem_insert, mem_singleton, mem_map,
           coe_toEmbedding]; constructor
         · rintro (rfl | rfl | rfl); exacts [⟨_, inr (inr rfl), rfl⟩, ⟨_, inr (inl rfl), rfl⟩, ⟨_,
           inl rfl, rfl⟩]
         · rintro ⟨_, rfl | rfl | rfl, rfl⟩; exacts [inr (inr rfl), inr (inl rfl), inl rfl]
     · exact ((hl i0).2 (congrArg Subtype.val (he.symm.trans hwy'))).elim
     · refine ⟨ψ (true, q7 k), fun hm => ?_, ?_⟩
       · rw [hk, mem_map_equiv] at hm
         simp [qo, k7 (r := s) (by omega) k] at hm
       · convert ((hψ_tri _).2 ⟨k, rfl⟩).2 using 1; rw [← hwy', ← he]; ext z; simp [z9]
   simp only [mem_insert, mem_singleton, not_or] at hwg
   have uk : M.IsCircuit {y, f i0, e i0, wg.1} := by
     have ul : ({wy, h6, wg} : Finset _).card = 3 := by
       rw [card_insert_of_notMem (by simp [Ne.symm hwg.1, Subtype.ext_iff, wy, h6, (hl i0).2.symm]),
         card_insert_of_notMem (by simp [Ne.symm hwg.2.1]), card_singleton]
     convert h9 hb ul hT1 using 1; ext z; simp only [wy, h6, mem_insert, mem_image, mem_singleton];
       constructor
     · rintro (rfl | rfl | rfl | rfl)
       exacts [inr ⟨wy, inl rfl, rfl⟩, inl rfl, inr ⟨h6, inr (inl rfl), rfl⟩,
         inr ⟨wg, inr (inr rfl), rfl⟩]
     · rintro (rfl | ⟨_, rfl | rfl | rfl, rfl⟩); exacts [inr (inl rfl), inl rfl, inr (inr (inl
       rfl)), inr (inr (inr rfl))]
   have u8 : wg.1 ≠ e i1 := fun h => hwg.2.2 (Subtype.ext h)
   have hmem : ∀ (j j' : Fin s), j.1 = j'.1 + 1 → 0 < j'.1 →
       wg.1 ∈ ({e j', f j, e j} : Finset E) := fun j j' hjj hj0 => by
     by_contra hno; refine u0 uk (u9 hjj ▸ hq j) fun w hw1 hw2 => ?_
     simp only [mem_insert, mem_singleton] at hw1 hw2 hno
     rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h
     exacts [(o j' i0 h.symm), by have := t h; dsimp [i0] at this; omega, (o j i0 h.symm),
       by have := h8 h; dsimp [i0] at this; omega, o i0 j h,
       by have := h8 h; dsimp [i0] at this; omega,
       hno (inl h), hno (inr (inl h)), hno (inr (inr h))]
   have m2 := hmem i2 i1 rfl (by simp [i1]); have m3 := hmem i3 i2 rfl (by simp [i2])
   have m4 := hmem i4 i3 rfl (by simp [i3])
   simp only [mem_insert, mem_singleton] at m2 m3 m4; have hp : wg.1 = e i2 := by
     rcases m2.resolve_left u8 with h | h
     · rcases m3 with h' | h' | h'
       exacts [(o i2 i2 (h'.symm.trans h)).elim, by have := t (h.symm.trans h'); dsimp [i2,
                                                     i3] at this; omega,
         (o i3 i2 (h'.symm.trans h)).elim]
     · exact h
   rcases m4 with h | h | h
   exacts [by have := h8 (hp.symm.trans h); dsimp [i2, i3, i4] at this; omega, o i2 i4
               (hp.symm.trans h),
     by have := h8 (hp.symm.trans h); dsimp [i2, i3, i4] at this; omega]
 · exact c (q7 k) (true, q7 k) (false, q7 k) (by rw [hc, qo, kg (r := s) (by omega)])
     (by simp [qo, k7 (r := s) (by omega) k])
     (by simp [qo, k7 (r := s) (by omega) k,
       gf (r := s) (by omega) k])
private theorem f9
   (M : FinMatroid E) {r : ℕ} (hr : 4 ≤ r) (hMr : M.rank = r) (hE : Fintype.card E = 2 * r)
   (hg : M.HasGirthFour) (o : M.HasCogirthFour)
   (h6 : ∀ (x y : E), x ≠ y → 2 ^ (r - 1) - 2 ≤ (M.cdMinor x y).bcCount ∧
     ((M.cdMinor x y).bcCount < 2 ^ (r - 1) → j5 (r - 1) (by omega) (M.cdMinor x y))) :
   2 ^ r ≤ M.bcCount := by
 by_cases h9 : r = 4 ∨ r = 5
 · exact fp M h9 hMr hE hg o fun x y hxy => (h6 x y hxy).1
 · let s := r - 1; have h7 : 5 ≤ s := by omega
   have ha : M.IsSimple := fun C hC => le_trans (by omega) (hg C hC)
   have l : M.IsCosimple := fun K hK => le_trans (by omega) (o K hK)
   have h0 : 2 ≤ M.rank := by omega
   have hb : Fintype.card E = 2 * M.rank := by rw [hE, hMr]
   have h8 : ∀ a b (h5 : a ≠ b), ¬ j5 s (by omega) (M.cdMinor a b) →
      2 ^ s ≤ M.cdMinorCount a b := fun a b h5 hn =>
     (gd M h5 (by omega) (q5 M ha a)
      (qc M l a b)) ▸ Nat.le_of_not_lt fun hm => hn ((h6 a b h5).2 hm)
   have hf : (2 ^ r) ^ 2 = 4 * 2 ^ s * 2 ^ s := by
     rw [show r = s + 1 by omega, pow_succ']; ring
   have q : ∀ u v : E, u ≠ v → ¬ j5 s (by omega) (M.cdMinor u v) →
      ¬ j5 s (by omega) (M.cdMinor v u) → 2 ^ r ≤ M.bcCount :=
     fun u v huv h1 h2 => by
      have hh : 4 * M.cdMinorCount u v * M.cdMinorCount v u ≤ M.bcCount ^ 2 :=
       bcCount_sq_ge_four_mul_minor M h0 hb huv
      have t := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (h8 u v huv h1)) (h8 v u huv.symm h2)
      rw [← hf] at t; exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).1 (t.trans hh)
   by_cases h3 : ∃ x y : E, ∃ _ : x ≠ y, j5 s (by omega) (M.cdMinor x y)
   · obtain ⟨x, y, hxy, hww⟩ := h3
     obtain ⟨φ, c, w⟩ := gs (by omega : 4 ≤ s) hww
     let ρ := qv s (by omega); let φ' := ρ.trans φ
     have hρ0 : ρ (true, ⟨0, by omega⟩) = (true, ⟨1, by omega⟩) := Prod.ext rfl (Fin.ext (by
      change (s + 1 - 0) % s = 1
      rw [show s + 1 - 0 = 1 + s by omega, add_mod_right, mod_eq_of_lt (by omega)]))
     have hρ1 : ρ (true, ⟨1, by omega⟩) = (true, ⟨0, by omega⟩) := by simp [ρ, qv]
     have hi : ∀ i, (M.cdMinor x y).IsCircuit ((z9 s i).map φ'.toEmbedding) := fun i => by
      obtain ⟨j, hj⟩ := (zf s (by omega) _).1 ⟨by rw [card_map, ji s (by omega)],
        (k3 ρ (jk s (by omega)) _).1 (((zf s (by omega) _).2 ⟨i, rfl⟩).2)⟩
      convert ((c _).2 ⟨j, rfl⟩).2 using 1; rw [← hj, Finset.map_map]; rfl
     have hl : ∀ i, (M.cdMinor x y).IsCocircuit ((qo s i).map φ'.toEmbedding) := fun i => by
      have hd : ∀ B, B ∈ (whirlMatroid s (by omega)).dual.bases ↔
         B.map ρ.toEmbedding ∈ (whirlMatroid s (by omega)).dual.bases := fun B => by
       rw [q9, q9, jk s (by omega), gq]
      obtain ⟨j, hj⟩ := (km s (by omega) _).1 ⟨by rw [card_map, fg s (by omega)],
        (k3 ρ hd _).1 (((km s (by omega) _).2 ⟨i, rfl⟩).2)⟩
      convert ((w _).2 ⟨j, rfl⟩).2 using 1; rw [← hj, Finset.map_map]; rfl
     refine q _ _ (fun h => by have := congrArg (fun p => p.2.1) (φ.injective (Subtype.ext h)); simp
                                at this)
      (jx M h7 hg o hxy φ (fun i => ((c _).2 ⟨i, rfl⟩).2) (fun i => ((w _).2 ⟨i, rfl⟩).2)) ?_
     have h2 := jx M h7 hg o hxy φ' hi hl
     have e0 : (φ' (true, ⟨0, by omega⟩)).1 = (φ (true, ⟨1, by omega⟩)).1 := congrArg Subtype.val
       (congrArg φ hρ0)
     have e1 : (φ' (true, ⟨1, by omega⟩)).1 = (φ (true, ⟨0, by omega⟩)).1 := congrArg Subtype.val
       (congrArg φ hρ1)
     rwa [e0, e1] at h2
   · obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (α := E) (by omega)
     exact q u v huv (fun h => h3 ⟨u, v, huv, h⟩) (fun h => h3 ⟨v, u, huv.symm, h⟩)
end

/-! ## Section 6: Sub-`2^r` Rigidity and Proof of Conjecture 6.6 -/

section
variable {E : Type*} [DecidableEq E] [Fintype E]
private theorem kn (M : FinMatroid E) {p q t : E} (hT : M.IsCircuit {p, q, t})
  {A : Finset E} (hp : p ∈ A) (hq : q ∉ A) (ht : t ∉ A) :
  insert q A ∈ M.bases ↔ insert t A ∈ M.bases := by
 have hd : ∀ u v, M.IsCircuit {p, u, v} → u ∉ A → v ∉ A →
   insert u A ∈ M.bases → insert v A ∈ M.bases := fun u v hC hu hv hB => by
  have hc : (insert v A).card = M.rank := by
   rw [card_insert_of_notMem hv, ← q4 M hB, card_insert_of_notMem hu]
  refine (q6 M _).2 ⟨(q3 M _).2 (le_antisymm (kz M _) ?_), hc⟩
  have w := z3 M hC (by simp : u ∈ ({p, u, v} : Finset E)) (S := insert v A) fun z hz => by
    have h1 := ne_of_mem_erase hz; have h2 := mem_of_mem_erase hz
    simp only [mem_insert, mem_singleton] at h2 ⊢
    rcases h2 with rfl | rfl | rfl; exacts [inr hp, (h1 rfl).elim, inl rfl]
  have c := ((q3 M _).1 ⟨_, hB, Subset.rfl⟩).trans (q4 M hB)
  have := zw M (insert_subset_insert u (subset_insert v A)); omega
 exact ⟨hd q t hT hq ht, hd t q (p3s p q t ▸ hT) ht hq⟩
private theorem jo
  (M : FinMatroid E) {p q t : E} (c : p ≠ q) (o : p ≠ t) (hK : M.IsCocircuit {p, q, t})
  {A : Finset E} (hp : p ∉ A) (hq : q ∉ A) (ht : t ∉ A) :
  insert q A ∈ M.bases ↔ insert t A ∈ M.bases := by
 by_cases w : q = t; · rw [w]
 let D := ((univ \ A).erase q).erase t
 have hc : ∀ u v, u ≠ v → u ∉ A → (u = q ∧ v = t ∨ u = t ∧ v = q) →
    univ \ insert v D = insert u A := fun u v huv hu hor => by
  ext z; by_cases zu : z = u; · subst zu; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [D, huv]
  · by_cases zv : z = v; · subst zv; rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [D, huv.symm,
    ht, hq]
    · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [D, zu, zv]
 have hs := kn M.dual hK (mem_erase.2 ⟨o, mem_erase.2 ⟨c, mem_sdiff.2 ⟨mem_univ p, hp⟩⟩⟩)
  (fun h => ne_of_mem_erase (mem_of_mem_erase h) rfl) (notMem_erase t _)
 rw [q9, q9, hc t q (Ne.symm w) ht (inr ⟨rfl, rfl⟩),
  hc q t w hq (inl ⟨rfl, rfl⟩)] at hs; exact hs.symm
private theorem pak (M1 M2 : FinMatroid E) {a b c d v : E}
   (ho : a ≠ b) (hp : a ≠ c) (hf : b ≠ c) (hj : b ≠ d) (hq : b ≠ v)
   (hb : c ≠ d) (ht : c ≠ v)
   (o : M1.IsCircuit {a, b, c}) (l : M2.IsCircuit {a, b, c})
   (h0 : M1.IsCocircuit {b, c, d}) (h3 : M2.IsCocircuit {b, c, d})
   (h7 : M1.IsCircuit {c, d, v}) (h8 : M2.IsCircuit {c, d, v})
   (w : ∀ X : Finset E, b ∉ X → c ∉ X → (insert b X ∈ M1.bases ↔ insert b X ∈ M2.bases)) :
   M1.bases = M2.bases := by
 have h9 : ∀ B, b ∉ B → c ∉ B → (B ∈ M1.bases ↔ B ∈ M2.bases) := fun B h6 q => by
   by_cases hu : d ∈ B
   · have hb' : b ∉ B.erase d := fun h => h6 (mem_of_mem_erase h)
     have hc' : c ∉ B.erase d := fun h => q (mem_of_mem_erase h)
     have hd' := notMem_erase d B; rw [← insert_erase hu,
       jo M1 hb hf.symm (p3c b c d ▸ h0) hc' hd' hb',
       jo M2 hb hf.symm (p3c b c d ▸ h3) hc' hd' hb',
       w _ hb' hc']
   · have hl : ∀ N : FinMatroid E, N.IsCocircuit {b, c, d} → B ∉ N.bases := fun N hK hB =>
       hK.1 ⟨univ \ B, (q9 N _).2
         ((Finset.sdiff_sdiff_eq_self (subset_univ B)).symm ▸ hB), fun z hz =>
         mem_sdiff.2 ⟨mem_univ z, by
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption⟩⟩
     exact iff_of_false (hl M1 h0) (hl M2 h3)
 ext B; by_cases h6 : b ∈ B <;> by_cases q : c ∈ B
 · by_cases hv : a ∈ B
   · have hs : ({a, b, c} : Finset E) ⊆ B := fun z hz => by
       simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
     exact iff_of_false (fun h => o.1 ⟨B, h, hs⟩) (fun h => l.1 ⟨B, h, hs⟩)
   · have hg : b ∈ B.erase c := mem_erase.2 ⟨hf, h6⟩
     have hh := notMem_erase c B; have hm : a ∉ B.erase c := fun h => hv (mem_of_mem_erase h)
     rw [← insert_erase q, kn M1 (p3c a b c ▸ o) hg hh hm, kn M2 (p3c a b c ▸ l) hg hh hm,
       show insert a (B.erase c) = insert b (insert a ((B.erase c).erase b)) by
         rw [insert_comm, insert_erase hg],
       w _ (by simp [ho.symm]) (fun h => by
         rcases mem_insert.1 h with h1 | h2
         exacts [hp h1.symm, hh (mem_of_mem_erase h2)])]
 · rw [← insert_erase h6]
   exact w _ (notMem_erase b B) fun h => q (mem_of_mem_erase h)
 · let X := B.erase c
   have h5 : b ∉ X := fun h => h6 (mem_of_mem_erase h)
   have t := notMem_erase c B; by_cases hn : a ∈ X
   · rw [← insert_erase q, kn M1 (p3s a b c ▸ o) hn t h5, kn M2 (p3s a b c ▸ l) hn t h5, w X h5 t]
   · by_cases ha : d ∈ X
     · by_cases hi : v ∈ X
       · have hs : ({c, d, v} : Finset E) ⊆ B := fun z hz => by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl
          exacts [q, mem_of_mem_erase ha, mem_of_mem_erase hi]
         exact iff_of_false (fun h => h7.1 ⟨B, h, hs⟩) (fun h => h8.1 ⟨B, h, hs⟩)
       · rw [← insert_erase q, kn M1 ((p3c c d v).trans (p3s d v c) ▸ h7) ha t hi,
          kn M2 ((p3c c d v).trans (p3s d v c) ▸ h8) ha t hi,
          h9 _ (fun h => (mem_insert.1 h).elim (fun e => hq e) h5)
           (fun h => (mem_insert.1 h).elim (fun e => ht e) t)]
     · rw [← insert_erase q, jo M1 hb.symm hj.symm ((p3s b c d).trans (p3c b d c) ▸ h0) ha t h5,
         jo M2 hb.symm hj.symm ((p3s b c d).trans (p3c b d c) ▸ h3) ha t h5,
         w X h5 t]
 · exact h9 B h6 q
private theorem ce (isWhirl : Bool) {s : ℕ} (hs : 3 ≤ s) (k : Fin s) (B : Finset (Bool × Fin s)) :
  let W := if isWhirl then whirlMatroid s hs else wheelMatroid s hs
  B ∈ W.bases ↔ B.map (zp s k).symm.toEmbedding ∈ W.bases := by
 have hw : ∀ A, A ∈ (wheelMatroid s hs).bases ↔
   A.map (zp s k).symm.toEmbedding ∈ (wheelMatroid s hs).bases := fun A => by
  have h := (cl hs k (A.map (zp s k).symm.toEmbedding)).symm
  convert h using 2; ext z; simp
 cases isWhirl; · exact hw B
 simp only [↓reduceIte, q8, hw B]
 have hr : (rimEdges s).map (zp s k).symm.toEmbedding = rimEdges s := by
  ext ⟨bl, i⟩; simp only [mem_map_equiv, symm_symm, rimEdges, mem_filter, mem_univ, true_and]; rfl
 exact or_congr ⟨fun h => h ▸ hr, fun h => map_injective _ (h.trans hr.symm)⟩ Iff.rfl
private theorem ff (i0 : Fin 3) : ∃ τ : Bool × Fin 3 ≃ Bool × Fin 3,
    (∀ B, B ∈ (wheelMatroid 3 (by omega)).bases ↔
     B.map τ.toEmbedding ∈ (wheelMatroid 3 (by omega)).bases) ∧
    τ (true, i0) = (true, i0) ∧ τ (true, q7 i0) = (false, i0) ∧
    τ (false, i0) = (true, q7 i0) ∧ τ (true, qw i0) = (false, qw i0) ∧
    τ (false, qw i0) = (true, qw i0) ∧ τ (false, q7 i0) = (false, q7 i0) := by
 have h1 := k7 (r := 3) (by omega) i0
 have h2 := jr (by omega) i0
 have h3 := gf (by omega) i0
 have w : ∀ j : Fin 3, j = i0 ∨ j = q7 i0 ∨ j = qw i0 := fun j => by
  have : ({i0, q7 i0, qw i0} : Finset (Fin 3)) = univ := eq_univ_of_card _ (by
     rw [card_insert_of_notMem (by simp [h1.symm, h2.symm]),
      card_insert_of_notMem (by simp [h3]), card_singleton, Fintype.card_fin])
  have hj : j ∈ ({i0, q7 i0, qw i0} : Finset (Fin 3)) := this ▸ mem_univ j
  simpa only [mem_insert, mem_singleton] using hj
 let f : Bool × Fin 3 → Bool × Fin 3 := fun ⟨b, j⟩ =>
  if b then if j = i0 then (true, i0) else if j = q7 i0 then (false, i0) else (false, qw i0)
  else if j = i0 then (true, q7 i0) else if j = qw i0 then (true, qw i0) else (false, q7 i0)
 have t : Involutive f := fun ⟨b, j⟩ => by
  rcases w j with rfl | rfl | rfl <;> cases b <;> dsimp only [f]
  · simp [h1]
  · simp
  · simp [h1, h3]
  · simp [h1]
  · simp [h2, h3.symm]
  · simp [h2, h3.symm]
 let τ : Bool × Fin 3 ≃ Bool × Fin 3 := ⟨f, f, t, t⟩
 refine ⟨τ, fun B => ?_, if_pos rfl,
  by change f (true, q7 i0) = _; dsimp [f]; rw [if_neg h1, if_pos rfl],
  if_pos rfl,
  by change f (true, qw i0) = _; dsimp [f]; rw [if_neg h2, if_neg h3.symm],
  by change f (false, qw i0) = _; dsimp [f]; rw [if_neg h2, if_pos rfl],
  by change f (false, q7 i0) = _; dsimp [f]; rw [if_neg h1, if_neg h3]⟩
 let vo : Option (Fin 3) → Option (Fin 3)
  | none => some i0 | some j => if j = i0 then none else some j
 have o : Involutive vo := fun v => by
  cases v with | none => simp [vo] | some j => by_cases h : j = i0 <;> simp [vo, h]
 have h0 : q7 (q7 i0) = qw i0 := ((w _).resolve_left fun h => h3
  (paa (by omega) (h.trans (zq (r := 3) (by omega) i0).symm))).resolve_left
  (k7 (r := 3) (by omega) _)
 have l := zq (r := 3) (by omega) i0
 have c : ∀ e, wheelEnds 3 (τ e) = (vo (wheelEnds 3 e).1, vo (wheelEnds 3 e).2) ∨
    wheelEnds 3 (τ e) = (vo (wheelEnds 3 e).2, vo (wheelEnds 3 e).1) := fun ⟨b, j⟩ => by
  have hτ : ∀ p, τ p = f p := fun _ => rfl
  have wf : ∀ k, wheelEnds 3 (false, k) = (some k, some (q7 k)) := fun _ => rfl
  have wt : ∀ k, wheelEnds 3 (true, k) = (none, some k) := fun _ => rfl
  rcases w j with rfl | rfl | rfl <;> cases b <;> rw [hτ]
  · exact inl (by simp only [f, wf, wt, vo, Bool.false_eq_true, ↓reduceIte, h1])
  · exact inr (by simp only [f, wt, vo, ↓reduceIte])
  · exact inl (by simp only [f, wf, h0, vo, Bool.false_eq_true, ↓reduceIte, h1, h2, h3])
  · exact inl (by simp only [f, wf, wt, vo, ↓reduceIte, h1])
  · exact inr (by simp only [f, wf, wt, l, vo, Bool.false_eq_true, ↓reduceIte, h2])
  · exact inr (by simp only [f, wf, wt, l, vo, ↓reduceIte, h2, h3.symm])
 have hd : ∀ A ∈ (wheelMatroid 3 (by omega)).bases,
    A.map τ.toEmbedding ∈ (wheelMatroid 3 (by omega)).bases := fun A hA => by
  obtain ⟨hc, hco⟩ := (qm (wheelEnds 3) A).1 hA
  refine (qm (wheelEnds 3) _).2 ⟨by rwa [card_map], fun u v => ?_⟩
  suffices ∀ p q, ReflTransGen (gAdj (wheelEnds 3) A) p q →
     ReflTransGen (gAdj (wheelEnds 3) (A.map τ.toEmbedding)) (vo p) (vo q) by
    simpa [o u, o v] using this (vo u) (vo v) (hco (vo u) (vo v))
  intro p q h5; induction h5 with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨e, he, hr⟩ := hs; refine ih.tail ⟨τ e, mem_map_of_mem _ he, ?_⟩
    rcases hr with h | h <;> rw [← (mk.inj h).1, ← (mk.inj h).2]
    exacts [c e, (c e).symm]
 exact ⟨hd B, fun h => by
  convert hd _ h using 1; ext z; simp only [mem_map_equiv]
  change z ∈ B ↔ f (f z) ∈ B; rw [t z]⟩
private theorem fc (isWhirl : Bool) {m : ℕ} (hm : 3 ≤ m) :
   let W := if isWhirl then whirlMatroid (m + 1) (by omega) else wheelMatroid (m + 1) (by omega)
   let Wm := if isWhirl then whirlMatroid m hm else wheelMatroid m hm
   let e0 : Bool × Fin (m + 1) := (false, ⟨0, by omega⟩)
   let f0 : Bool × Fin (m + 1) := (true, ⟨0, by omega⟩)
   ∃ ψ : {z : Bool × Fin (m + 1) // z ≠ e0 ∧ z ≠ f0} ≃ Bool × Fin m,
     (∀ w, ψ w = (w.1.1, ⟨w.1.2.1 - 1, by
      have := w.1.2.2; have : w.1.2.1 ≠ 0 := fun h => by
       rcases w with ⟨⟨_ | _, i⟩, h1, h2⟩; exacts [h1 (Prod.ext rfl (Fin.ext h)),
        h2 (Prod.ext rfl (Fin.ext h))]
      omega⟩)) ∧
     (∀ A, A ∈ (W.cdMinor e0 f0).bases ↔ A.map ψ.toEmbedding ∈ Wm.bases) := by
 intro W Wm e0 f0; have hr : 3 ≤ m + 1 := by omega
 obtain ⟨ψ, hψp, hψm⟩ := j3 hm; have hψb : ∀ w, (ψ w).1 = w.1.1 := fun w => (hψp w).1
 have hψv : ∀ w, (ψ w).2.1 = w.1.2.1 - 1 := fun w => (hψp w).2
 have c : e0 ≠ f0 := fun h => Bool.noConfusion (mk.inj h).1
 refine ⟨ψ, fun w => Prod.ext (hψb w) (Fin.ext (hψv w)), fun A => ?_⟩
 cases isWhirl; · exact hψm A
 simp only [W, Wm, ↓reduceIte]; have hs := jp (m + 1) hr; have hcs := gz (m + 1) hr
 have o := zl (m + 1) hr; have q := ka (m + 1) hr; rw [qr _ c (q5 _ hs e0)
     (fun h => by have := hcs _ h; simp at this),
   q8, ← qr _ c (q5 _ o e0) (fun h => by have := q _ h; simp at this), hψm A]
 conv_rhs => rw [q8]
 refine or_congr_left ?_
 have t : ∀ z : Bool × Fin (m + 1),
     z ∈ insert e0 (A.image Subtype.val) ↔ z = e0 ∨ ∃ w ∈ A, w.1 = z := fun z => by
   simp [mem_insert, mem_image]
 constructor
 · intro h; ext ⟨bl, j⟩
   have hm := (Finset.ext_iff.1 h (bl, ⟨j.1 + 1, by omega⟩)).2
   simp only [rimEdges, mem_filter, mem_univ, true_and, mem_map_equiv]; cases bl
   · have hm' := ((t _).1 (hm (by simp [rimEdges]))).resolve_left fun e =>
      succ_ne_zero j.1 (congrArg (fun p : Bool × Fin (m + 1) => p.2.1) e)
     obtain ⟨w, hw, he⟩ := hm'; refine iff_of_true (by
      suffices hs : ψ.symm (false, j) = w from hs.symm ▸ hw
      refine ψ.injective ?_; rw [ψ.apply_symm_apply]
      exact Prod.ext ((hψb w).trans (congrArg Prod.fst he)).symm
       (Fin.ext (by rw [hψv w, he]; dsimp only; omega))) rfl
   · refine iff_of_false (fun hA => ?_) Bool.noConfusion
     have := (Finset.ext_iff.1 h (ψ.symm (true, j)).1).1 (by rw [t]; exact inr ⟨_, hA, rfl⟩)
     have l : (ψ.symm (true, j)).1.1 = true := (hψb _).symm.trans (by rw [ψ.apply_symm_apply])
     exact Bool.noConfusion (l.symm.trans (mem_filter.1 this).2)
 · intro h; ext ⟨bl, k⟩
   simp only [t, rimEdges, mem_filter, mem_univ, true_and]; cases bl
   · refine iff_of_true ?_ rfl
     by_cases hk : k.1 = 0; · exact inl (Prod.ext rfl (Fin.ext hk))
     have hj : (false, ⟨k.1 - 1, by omega⟩) ∈ A.map ψ.toEmbedding := h.symm ▸ by simp [rimEdges]
     obtain ⟨w, hw, he⟩ := mem_map.1 hj
     refine inr ⟨w, hw, Prod.ext ((hψb w).symm.trans (congrArg Prod.fst he)) (Fin.ext ?_)⟩
     have hv := (hψv w).symm.trans (congrArg (fun p => p.2.1) he)
     have h5 : w.1.2.1 ≠ 0 := fun h0 => w.2.1 (Prod.ext
      ((hψb w).symm.trans (congrArg Prod.fst he)) (Fin.ext h0))
     have h1 : w.1.2.1 ≠ 0 := h5; have h2 : w.1.2.1 - 1 = k.1 - 1 := hv
     have h3 : k.1 ≠ 0 := hk; exact (by omega : w.1.2.1 = k.1)
   · refine iff_of_false ?_ Bool.noConfusion
     rintro (he | ⟨w, hw, hw'⟩); · exact Bool.noConfusion (mk.inj he).1
     have : ψ w ∈ rimEdges m := h ▸ mem_map_of_mem _ hw
     exact Bool.noConfusion (((congrArg Prod.fst hw').symm.trans (hψb w).symm).trans
      (mem_filter.1 this).2)
private theorem cp (isWhirl : Bool) {r : ℕ} (hr : 4 ≤ r) (M : FinMatroid E)
  (hs : M.IsSimple) (hcs : M.IsCosimple)
  {a b c d v : E} (hj : a ≠ b) (hl : a ≠ c) (h5 : b ≠ c) (hm : b ≠ d)
  (hn : b ≠ v) (ho : c ≠ d) (hq : c ≠ v)
  (ht : M.IsCircuit {a, b, c}) (hu : M.IsCocircuit {b, c, d}) (hv : M.IsCircuit {c, d, v})
  (φ : Bool × Fin (r - 1) ≃ {z : E // z ≠ b ∧ z ≠ c})
  (hφ : ∀ A, A ∈ (if isWhirl then whirlMatroid (r - 1) (by omega)
    else wheelMatroid (r - 1) (by omega)).bases ↔ A.map φ.toEmbedding ∈ (M.cdMinor b c).bases)
  (hφa : (φ (true, ⟨0, by omega⟩)).1 = a) (hφd : (φ (false, ⟨0, by omega⟩)).1 = d)
  (hφv : (φ (true, ⟨1, by omega⟩)).1 = v) :
  IsMatroidIso M (if isWhirl then whirlMatroid r (by omega) else wheelMatroid r (by omega)) := by
 obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
 have h3 : 3 ≤ s := by omega
 have l : 3 ≤ s + 1 := by omega
 let W := if isWhirl then whirlMatroid (s + 1) l else wheelMatroid (s + 1) l
 let Ws := if isWhirl then whirlMatroid s h3 else wheelMatroid s h3
 let e0 : Bool × Fin (s + 1) := (false, ⟨0, by omega⟩)
 let f0 : Bool × Fin (s + 1) := (true, ⟨0, by omega⟩)
 obtain ⟨ψ, hψ, hψm⟩ := fc isWhirl h3; let α : Bool × Fin s ≃ Bool × Fin s :=
  (qv s h3).trans (zp s ⟨1, by omega⟩)
 have hα : ∀ A, A ∈ Ws.bases ↔ A.map α.toEmbedding ∈ Ws.bases := fun A => by
  have h1 : A ∈ Ws.bases ↔ A.map (qv s h3).toEmbedding ∈ Ws.bases := by
    cases isWhirl; exacts [jj s h3 A, jk s h3 A]
  have h2 : ∀ B, B ∈ Ws.bases ↔ B.map (zp s ⟨1, by omega⟩).toEmbedding ∈ Ws.bases := by
    intro B; have := (ce isWhirl h3 ⟨1, by omega⟩ (B.map (zp s ⟨1, by omega⟩).toEmbedding)).symm
    exact (Eq.to_iff (congrArg (· ∈ Ws.bases) (Finset.ext fun z => by
     simp [mem_map_equiv]))).trans this
  refine h1.trans ((h2 _).trans ?_); rw [Finset.map_map]; rfl
 let θ := (ψ.trans α).trans φ
 let toE : Bool × Fin (s + 1) → E := fun p =>
  if h1 : p = e0 then b else if h2 : p = f0 then c else (θ ⟨p, h1, h2⟩).1
 have h6 : Injective toE := fun p q he => by
  dsimp only [toE] at he; by_cases p1 : p = e0
  · rw [dif_pos p1] at he
    by_cases q1 : q = e0; · exact p1.trans q1.symm
    rw [dif_neg q1] at he; split_ifs at he; exacts [(h5 he).elim, ((θ _).2.1 he.symm).elim]
  rw [dif_neg p1] at he; by_cases p2 : p = f0
  · rw [dif_pos p2] at he
    by_cases q1 : q = e0; · rw [dif_pos q1] at he; exact (h5 he.symm).elim
    rw [dif_neg q1] at he; by_cases q2 : q = f0; · exact p2.trans q2.symm
    rw [dif_neg q2] at he; exact ((θ _).2.2 he.symm).elim
  rw [dif_neg p2] at he; by_cases q1 : q = e0; · rw [dif_pos q1] at he; exact ((θ _).2.1 he).elim
  rw [dif_neg q1] at he; by_cases q2 : q = f0; · rw [dif_pos q2] at he; exact ((θ _).2.2 he).elim
  rw [dif_neg q2] at he; exact congrArg Subtype.val (θ.injective (Subtype.ext he))
 let Ψ : Bool × Fin (s + 1) ≃ E := ofBijective toE
  ((Fintype.bijective_iff_injective_and_card toE).2 ⟨h6, by
    have := qp h5; have := Fintype.card_congr φ; rw [qe] at this ⊢; omega⟩)
 suffices M.bases = (W.mapEquiv Ψ).bases from ⟨Ψ.symm, fun B => by rw [this, kp]⟩
 have hα0 : α (true, ⟨0, by omega⟩) = (true, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext (by
  change ((s + 1 - 0) % s + s - 1) % s = 0
  rw [show s + 1 - 0 = 1 + s by omega, add_mod_right, mod_eq_of_lt (by omega : 1 < s),
    show 1 + s - 1 = s by omega, mod_self]))
 have hαd : α (false, ⟨s - 1, by omega⟩) = (false, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext (by
  change ((s - (s - 1)) % s + s - 1) % s = 0
  rw [show s - (s - 1) = 1 by omega, mod_eq_of_lt (by omega : 1 < s),
    show 1 + s - 1 = s by omega, mod_self]))
 have hαv : α (true, ⟨s - 1, by omega⟩) = (true, ⟨1, by omega⟩) := Prod.ext rfl (Fin.ext (by
  change ((s + 1 - (s - 1)) % s + s - 1) % s = 1
  rw [show s + 1 - (s - 1) = 2 by omega, mod_eq_of_lt (by omega : 2 < s),
    show 2 + s - 1 = 1 + s by omega, add_mod_right, mod_eq_of_lt (by omega : 1 < s)]))
 have hΨb : Ψ e0 = b := by simp [Ψ, toE]
 have hΨc : Ψ f0 = c := by simp [Ψ, toE, e0, f0]
 have hΨa : Ψ (true, ⟨1, by omega⟩) = a := by
  have h1 : ((true, ⟨1, by omega⟩) : Bool × Fin (s + 1)) ≠ e0 := by simp [e0]
  have h2 : ((true, ⟨1, by omega⟩) : Bool × Fin (s + 1)) ≠ f0 := by simp [f0, Fin.ext_iff]
  change toE (true, ⟨1, by omega⟩) = a; dsimp only [toE]; rw [dif_neg h1, dif_neg h2]
  exact (congrArg Subtype.val (congrArg φ ((congrArg α (hψ ⟨(true, ⟨1, by omega⟩), h1, h2⟩)).trans
    hα0))).trans hφa
 have hΨd : Ψ (false, ⟨s, by omega⟩) = d := by
  have h1 : ((false, ⟨s, by omega⟩) : Bool × Fin (s + 1)) ≠ e0 := fun h => by
    have := congrArg (fun x => x.2.1) h; dsimp [e0] at this; omega
  have h2 : ((false, ⟨s, by omega⟩) : Bool × Fin (s + 1)) ≠ f0 := by simp [f0]
  change toE (false, ⟨s, by omega⟩) = d; dsimp only [toE]; rw [dif_neg h1, dif_neg h2]
  exact (congrArg Subtype.val (congrArg φ ((congrArg α (hψ ⟨(false, ⟨s, by omega⟩), h1, h2⟩)).trans
    hαd))).trans hφd
 have hΨv : Ψ (true, ⟨s, by omega⟩) = v := by
  have h1 : ((true, ⟨s, by omega⟩) : Bool × Fin (s + 1)) ≠ e0 := by simp [e0]
  have h2 : ((true, ⟨s, by omega⟩) : Bool × Fin (s + 1)) ≠ f0 := fun h => by
    have := congrArg (fun x => x.2.1) h; dsimp [f0] at this; omega
  change toE (true, ⟨s, by omega⟩) = v; dsimp only [toE]; rw [dif_neg h1, dif_neg h2]
  exact (congrArg Subtype.val (congrArg φ ((congrArg α (hψ ⟨(true, ⟨s, by omega⟩), h1, h2⟩)).trans
    hαv))).trans hφv
 clear hα0 hαd hαv
 have h7 : ∀ C, W.IsCircuit C → (W.mapEquiv Ψ).IsCircuit (C.map Ψ.toEmbedding) := fun C =>
  (k3 Ψ (fun B => by rw [kp]; convert Iff.rfl using 2; ext z; simp) C).1
 have ha : ∀ K, W.IsCocircuit K → (W.mapEquiv Ψ).IsCocircuit (K.map Ψ.toEmbedding) := fun K =>
  (k3 Ψ (fun B => by
    rw [q9, q9, kp, ← gq Ψ B]
    convert Iff.rfl using 2; ext z; simp) K).1
 have h8 : ∀ i, W.IsCircuit (z9 (s + 1) i) := fun i => by
  cases isWhirl; exacts [((zo _ l _).2 (inl ⟨i, rfl⟩)).2, ((zf _ l _).2 ⟨i, rfl⟩).2]
 have hb : ∀ i, W.IsCocircuit (qo (s + 1) i) := fun i => by
  cases isWhirl; exacts [((ja _ l _).2 (inl ⟨i, rfl⟩)).2, ((km _ l _).2 ⟨i, rfl⟩).2]
 have hf : q7 (⟨0, by omega⟩ : Fin (s + 1)) = ⟨1, by omega⟩ :=
  Fin.ext (by simp [q7, mod_eq_of_lt (by omega : 1 < s + 1)])
 have hg : q7 (⟨s, by omega⟩ : Fin (s + 1)) = ⟨0, by omega⟩ := Fin.ext (by simp [q7])
 have hh : qw (⟨0, by omega⟩ : Fin (s + 1)) = ⟨s, by omega⟩ :=
  Fin.ext (by simp [qw, mod_eq_of_lt (by omega : s < s + 1)])
 have o : ∀ p q t : Bool × Fin (s + 1),
    ({p, q, t} : Finset _).map Ψ.toEmbedding = {Ψ p, Ψ q, Ψ t} := fun p q t => by
  simp only [map_insert, map_singleton, coe_toEmbedding]
 have hy : (W.mapEquiv Ψ).IsCircuit {a, b, c} := by
  have h0 := h7 _ (h8 ⟨0, by omega⟩); dsimp only [z9] at h0
  rw [hf, o, hΨc, hΨb, hΨa] at h0; exact p3c c a b ▸ p3s c b a ▸ h0
 have u0 : (W.mapEquiv Ψ).IsCocircuit {b, c, d} := by
  have h0 := ha _ (hb ⟨0, by omega⟩); dsimp only [qo] at h0
  rw [hh, o, hΨd, hΨb, hΨc] at h0; have h0' : (W.mapEquiv Ψ).IsCocircuit {c, b, d} := p3c d c b ▸ h0
  exact p3f c b d ▸ h0'
 have u1 : (W.mapEquiv Ψ).IsCircuit {c, d, v} := by
  have h0 := h7 _ (h8 ⟨s, by omega⟩); dsimp only [z9] at h0
  rw [hg, o, hΨv, hΨd, hΨc] at h0; exact p3c v c d ▸ p3s v d c ▸ h0
 clear h7 ha h8 hb hf hg hh hΨa hΨd hΨv; refine pak M (W.mapEquiv Ψ) hj hl h5 hm hn ho hq
  ht hy hu u0 hv u1 fun X u6 hi => ?_
 let S : Finset {z : Bool × Fin (s + 1) // z ≠ e0 ∧ z ≠ f0} := univ.filter fun w => (θ w).1 ∈ X
 have u2 : (S.map θ.toEmbedding).image Subtype.val = X := by
  ext z; simp only [S, mem_image, mem_map, mem_filter, mem_univ, true_and, coe_toEmbedding]
  exact ⟨fun ⟨_, ⟨w, hw, u7⟩, u8⟩ => u8 ▸ congrArg Subtype.val u7 ▸ hw, fun hz =>
    let wz : {u : E // u ≠ b ∧ u ≠ c} := ⟨z, fun h => u6 (h ▸ hz), fun h => hi (h ▸ hz)⟩
    ⟨wz, ⟨θ.symm wz, by rwa [θ.apply_symm_apply], θ.apply_symm_apply wz⟩, rfl⟩⟩
 have u3 : W.IsSimple := by cases isWhirl; exacts [zl _ l, jp _ l]
 have h9 : W.IsCosimple := by
  cases isWhirl; exacts [ka _ l, gz _ l]
 have u4 : (insert b X).map Ψ.symm.toEmbedding = insert e0 (S.image Subtype.val) := by
  ext p; simp only [mem_map_equiv, symm_symm, mem_insert,
    mem_image, S, mem_filter, mem_univ, true_and]
  by_cases p1 : p = e0; · subst p1; simp [hΨb]
  by_cases p2 : p = f0; · subst p2; simp [p1, hΨc, h5.symm, hi]
  have hp : Ψ p = (θ ⟨p, p1, p2⟩).1 := by change toE p = _; simp [toE, p1, p2]
  simp only [hp]; exact ⟨fun h => inr ⟨⟨p, p1, p2⟩, h.resolve_left (θ ⟨p, p1, p2⟩).2.1, rfl⟩,
    fun h => inr (by
     obtain ⟨w, hw, he⟩ := h.resolve_left p1
     rwa [show (⟨p, p1, p2⟩ : {z // z ≠ e0 ∧ z ≠ f0}) = w from Subtype.ext he.symm])⟩
 rw [kp, u4, ← qr W (by simp [e0, f0]) (q5 W u3 e0) (fun h => by have := h9 _ h; simp at this),
  hψm, hα]
 rw [Iff.comm]; refine (hφ ((S.map ψ.toEmbedding).map α.toEmbedding)).trans ?_
 rw [qg M h5 (q5 M hs b) (qc M hcs b c)]
 have u5 : ((S.map ψ.toEmbedding).map α.toEmbedding).map φ.toEmbedding = S.map θ.toEmbedding := by
  ext u; simp only [mem_map, coe_toEmbedding, θ, trans_apply]
  exact ⟨fun ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, he⟩ => ⟨w, hw, he⟩,
    fun ⟨w, hw, he⟩ => ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, he⟩⟩
 rw [u5, u2]
end

/-! ### Small-Rank Base Cases `r = 1, 2, 3` -/

section
variable {E : Type*} [DecidableEq E] [Fintype E]
private theorem pav
  (M : FinMatroid E) (hr : M.rank = 1) (hE : Fintype.card E = 2) (hpos : 0 < M.bcCount) :
  M.bcCount = 1 ∧ IsMatroidIso M (uniformMatroid 1 2 (by omega)) := by
 refine ⟨j4 M hr hE hpos, ?_⟩
 obtain ⟨B, hB⟩ := (zh M).1 hpos; obtain ⟨h1, h2⟩ := mem_filter.1 hB
 obtain ⟨x, rfl⟩ := card_eq_one.1 ((q4 M h1).trans hr)
 obtain ⟨y, hy⟩ := card_eq_one.1 ((q4 M h2).trans hr)
 have hxy : x ≠ y := fun h => (mem_sdiff.1 (hy ▸ mem_singleton_self y)).2 (h ▸ mem_singleton_self x)
 have hu : (univ : Finset E) = {x, y} := (eq_of_subset_of_card_le
  (subset_univ _) (by rw [card_univ, hE, card_pair hxy])).symm
 obtain ⟨φ⟩ := Fintype.truncEquivFinOfCardEq hE; refine ⟨φ, fun A => ?_⟩
 simp only [uniformMatroid, mem_powersetCard, subset_univ, true_and, card_map]
 refine ⟨fun h => (q4 M h).trans hr, fun hc => ?_⟩
 obtain ⟨z, rfl⟩ := card_eq_one.1 hc; rcases mem_insert.1 (hu ▸ mem_univ z) with rfl | hz
 exacts [h1, mem_singleton.1 hz ▸ hy ▸ h2]
private theorem ke (M : FinMatroid E) (hr : M.rank = 2) (hE : Fintype.card E = 4)
  (t : M.IsSimple ∨ M.IsCosimple) :
  M.bcCount = 3 ∧ IsMatroidIso M (uniformMatroid 2 4 (by omega)) := by
 have w : ∀ N : FinMatroid E, N.rank = 2 → N.IsSimple → N.bases = univ.powersetCard 2 :=
  fun N q o => Finset.ext fun B => by
   simp only [mem_powersetCard, subset_univ, true_and]; refine ⟨fun h => (q4 N h).trans q, fun hc =>
    (q6 N B).2 ⟨?_, hc.trans q.symm⟩⟩
   by_contra hd; obtain ⟨C, hCB, hCc⟩ := zg N hd; have := o C hCc; have := card_le_card hCB; omega
 have hb : M.bases = univ.powersetCard 2 := t.elim (w M hr) fun hcs => by
  have hd := w M.dual (by rw [gx, hE, hr]) hcs
  ext B; have h := Finset.ext_iff.1 hd (univ \ B)
  simp only [q9, Finset.sdiff_sdiff_eq_self (subset_univ B),
   mem_powersetCard, subset_univ, true_and,
   card_sdiff_of_subset (subset_univ B), card_univ, hE] at h
  have l : B.card ≤ 4 := hE ▸ card_le_univ B
  rw [h, mem_powersetCard]; simp only [subset_univ, true_and]; omega
 have c : M.baseCobase = univ.powersetCard 2 := by
  ext B; simp only [FinMatroid.baseCobase, mem_filter, hb, mem_powersetCard,
   subset_univ, true_and, card_sdiff_of_subset (subset_univ B),
   card_univ, hE]; omega
 have h2 := qn M (by omega)
 rw [c, card_powersetCard, card_univ, hE] at h2; obtain ⟨φ⟩ := Fintype.truncEquivFinOfCardEq hE
 exact ⟨by change 2 * M.bcCount = 6 at h2; omega,
  ⟨φ, fun B => by simp [hb, uniformMatroid, mem_powersetCard]⟩⟩
private theorem c5 (M : FinMatroid E) (hr : M.rank = 3) (hE : Fintype.card E = 6)
   (hs : M.IsSimple) (hcs : M.IsCosimple) :
   6 ≤ M.bcCount ∧
   (M.bcCount = 6 → IsMatroidIso M (wheelMatroid 3 (by omega))) ∧
   (M.bcCount = 7 → IsMatroidIso M (whirlMatroid 3 (by omega))) := by
 let P3 := (univ : Finset E).powersetCard 3
 have uc : P3.card = 20 := by rw [card_powersetCard, card_univ, hE]; rfl
 let T := P3.filter (· ∉ M.bases)
 have w : ∀ A ∈ T, A.card = 3 ∧ M.IsCircuit A := fun A hA => by
   obtain ⟨hP, hn⟩ := mem_filter.1 hA; have hc := (mem_powersetCard.1 hP).2
   exact ⟨hc, qq hs hc fun hi => hn ((q6 M A).2 ⟨hi, hc.trans hr.symm⟩)⟩
 have h9 : ∀ A1 ∈ T, ∀ A2 ∈ T, A1 ≠ A2 → (A1 ∩ A2).card ≤ 1 := fun A1 h₁ A2 h₂ h8 => by
   by_contra ur; obtain ⟨c1, C1⟩ := w A1 h₁; obtain ⟨c2, C2⟩ := w A2 h₂
   have ud : (A1 ∩ A2).card = 2 := by
     by_cases h3 : 3 ≤ (A1 ∩ A2).card
     · exact (h8 ((eq_of_subset_of_card_le inter_subset_left (by omega)).symm.trans
         (eq_of_subset_of_card_le inter_subset_right (by omega)))).elim
     · omega
   have ha : ∀ {A : Finset E}, A.card = 3 → M.IsCircuit A → M.rk A = 2 := fun {A} hc hC => by
     obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < A.card)
     have := (q3 M _).1 (hC.2 e he); have := card_erase_add_one he
     have := zw M (erase_subset e A); have := kz M A
     have : M.rk A ≠ 3 := fun h => hC.1 ((q3 M A).2 (h.trans hc.symm)); omega
   obtain ⟨e, he⟩ := zn (s := A1 ∩ A2) (t := A1) (by omega)
   have ue : (M.rk (A1 ∩ A2)) = 2 := ((q3 M _).1 (zm M
     (C1.2 e (mem_sdiff.1 he).1) fun z hz => mem_erase.2
       ⟨fun h => (mem_sdiff.1 he).2 (h ▸ hz), inter_subset_left hz⟩)).trans ud
   have uf := fv M A1 A2; rw [ha c1 C1, ha c2 C2, ue] at uf
   have hcu := card_union_add_card_inter A1 A2; let K := univ \ (A1 ∪ A2)
   have u8 : K.card = 2 := by
     rw [card_sdiff_of_subset (subset_univ _), card_univ, hE]; omega
   have hd := cc M K; rw [Finset.sdiff_sdiff_eq_self (subset_univ _), hr, u8] at hd
   obtain ⟨C', u6, u7⟩ := zg M.dual (by rw [q3, u8]; omega)
   have := hcs C' u7; have := card_le_card u6; omega
 have hb : ∀ e : E, (T.filter (e ∈ ·)).card ≤ 2 := fun e => by
   let Te := T.filter (e ∈ ·)
   have hle := card_le_card (s := Te.biUnion (·.erase e)) (t := univ.erase e) fun z hz => by
              obtain ⟨_, _, h⟩ := mem_biUnion.1 hz
              exact mem_erase.2 ⟨ne_of_mem_erase h, mem_univ z⟩
   rw [card_biUnion fun A1 h₁ A2 h₂ h8 => disjoint_left.2 fun z z1 z2 =>
       not_lt_of_ge (h9 A1 (mem_filter.1 h₁).1 A2 (mem_filter.1 h₂).1 h8)
         (one_lt_card.2 ⟨e, mem_inter.2 ⟨(mem_filter.1 h₁).2, (mem_filter.1 h₂).2⟩, z, mem_inter.2
          ⟨mem_of_mem_erase z1, mem_of_mem_erase z2⟩,
          (ne_of_mem_erase z1).symm⟩),
     sum_congr rfl fun A hA => show (A.erase e).card = 2 by
       rw [card_erase_of_mem (mem_filter.1 hA).2, (w A (mem_filter.1 hA).1).1],
     sum_const, smul_eq_mul, card_erase_of_mem (mem_univ e),
     card_univ, hE] at hle; omega
 have us : T.card ≤ 4 := by
   have ut : 3 * T.card = ∑ e : E, (T.filter (e ∈ ·)).card := by
     simp_rw [Finset.card_filter]; rw [sum_comm]
     simp only [sum_boole, Nat.cast_id, filter_univ_mem]
     rw [sum_congr rfl fun A hA => (w A hA).1, sum_const, smul_eq_mul, mul_comm]
   have uu := (sum_le_sum (s := (univ : Finset E)) (g := fun _ => 2)
     fun e _ => hb e).trans_eq (by rw [sum_const, smul_eq_mul, card_univ, hE])
   omega
 let Tc := T.image (univ \ ·)
 have hq : Tc.card = T.card := Finset.card_image_of_injOn fun A _ B _ h => by
   rw [← Finset.sdiff_sdiff_eq_self (subset_univ A), h, Finset.sdiff_sdiff_eq_self (subset_univ B)]
 have hf : T ∪ Tc ⊆ P3 := union_subset (filter_subset _ _) fun A hA => by
   obtain ⟨B, hB, rfl⟩ := mem_image.1 hA
   rw [mem_powersetCard, card_sdiff_of_subset (subset_univ B),
     card_univ, hE, (w B hB).1]; exact ⟨subset_univ _, rfl⟩
 have ug : M.baseCobase = P3 \ (T ∪ Tc) := by
   ext B; simp only [FinMatroid.baseCobase, mem_filter, mem_sdiff, mem_union,
     not_or, P3, T, Tc, mem_powersetCard, subset_univ, true_and, mem_image]
   refine ⟨fun ⟨h1, h2⟩ => ⟨(q4 M h1).trans hr, fun h => h.2 h1,
     fun ⟨A, hA, he⟩ => hA.2 (by rwa [← he, Finset.sdiff_sdiff_eq_self (subset_univ A)] at h2)⟩,
     fun ⟨hc, n1, n2⟩ => ⟨of_not_not fun h => n1 ⟨hc, h⟩, of_not_not fun h => n2 ⟨univ \ B, ⟨by
        rw [card_sdiff_of_subset (subset_univ B),
         card_univ, hE, hc], h⟩, Finset.sdiff_sdiff_eq_self (subset_univ B)⟩⟩⟩
 have uh := qn M (by omega)
 have ui := uc ▸ ug ▸ card_sdiff_add_card_eq_card hf; have hcu := card_union_le T Tc
 have hl : Disjoint T Tc → ∀ A1 ∈ T, ∀ A2 ∈ T, A1 ≠ A2 → (A1 ∩ A2).card = 1 :=
   fun hd A1 h₁ A2 h₂ h8 => le_antisymm (h9 A1 h₁ A2 h₂ h8) (Nat.pos_of_ne_zero fun h0 =>
     disjoint_left.1 hd h₂ (mem_image.2 ⟨A1, h₁, (eq_of_subset_of_card_le
       (fun z hz => mem_sdiff.2 ⟨mem_univ z, fun z1 => notMem_empty z
         (card_eq_zero.1 h0 ▸ mem_inter.2 ⟨z1, hz⟩)⟩)
       (by
        rw [card_sdiff_of_subset (subset_univ A1), card_univ, hE,
         (w A1 h₁).1, (w A2 h₂).1])).symm⟩))
 have c : ∀ C0 ∈ T, ∀ C₁ ∈ T, ∀ C₂ ∈ T, C0 ≠ C₁ → C₁ ≠ C₂ → C0 ≠ C₂ →
     Disjoint T Tc → ∃ φ : Bool × Fin 3 ≃ E,
       (∀ i : Fin 3, (z9 3 i).map φ.toEmbedding = ![C0, C₁, C₂] i) ∧
       (∀ A ∈ T, A ≠ C0 → A ≠ C₁ → A ≠ C₂ → A = (rimEdges 3).map φ.toEmbedding) := by
   intro C0 h0 C₁ h1 C₂ h2 h01 h12 h02 hdj
   have o : C0 ∩ C₁ ∩ C₂ = ∅ := eq_empty_iff_forall_notMem.2 fun e he => by
     obtain ⟨e0, e1⟩ := mem_inter.1 (mem_inter.1 he).1; have e2 := (mem_inter.1 he).2
     have hle := (card_le_card (s := {C0, C₁, C₂}) (t := T.filter (e ∈ ·)) fun A hA => by
       simp only [mem_insert, mem_singleton] at hA; rcases hA with rfl | rfl | rfl
       exacts [mem_filter.2 ⟨h0, e0⟩, mem_filter.2 ⟨h1, e1⟩, mem_filter.2 ⟨h2, e2⟩]).trans (hb e)
     rw [card_insert_of_notMem (by simp [h01, h02]),
       card_insert_of_notMem (by simp [h12]), card_singleton] at hle; omega
   obtain ⟨f1, hf1⟩ := card_eq_one.1 (hl hdj C0 h0 C₁ h1 h01)
   obtain ⟨f2, hf2⟩ := card_eq_one.1 (hl hdj C₁ h1 C₂ h2 h12)
   obtain ⟨f0, hf0⟩ := card_eq_one.1 (hl hdj C₂ h2 C0 h0 h02.symm)
   have m1 := mem_inter.1 (hf1 ▸ mem_singleton_self f1)
   have m2 := mem_inter.1 (hf2 ▸ mem_singleton_self f2)
   have m0 := mem_inter.1 (hf0 ▸ mem_singleton_self f0)
   have ht : f0 ≠ f1 := fun h => notMem_empty f0 (o ▸ by subst h; simp [m1.1, m1.2, m0.1])
   have ho : f1 ≠ f2 := fun h => notMem_empty f1 (o ▸ by subst h; simp [m1.1, m1.2, m2.2])
   have u9 : f2 ≠ f0 := fun h => notMem_empty f2 (o ▸ by subst h; simp [m0.2, m2.1, m2.2])
   have h5 : ∀ C ∈ T, ∀ u ∈ C, ∀ v ∈ C, u ≠ v → ∃ e, C = {u, e, v} ∧ e ≠ u ∧ e ≠ v :=
     fun C hC u hu v hv um => by
       obtain ⟨e, he⟩ := card_eq_one.1 (show ((C.erase u).erase v).card = 1 by
         rw [card_erase_of_mem (mem_erase.2 ⟨um.symm, hv⟩), card_erase_of_mem hu, (w C hC).1])
       have em := he ▸ mem_singleton_self e
       refine ⟨e, ?_, ne_of_mem_erase (mem_of_mem_erase em), ne_of_mem_erase em⟩
       ext z; by_cases zu : z = u; · subst zu; simp [hu]
       by_cases zv : z = v; · subst zv; simp [hv]
       simpa [zu, zv] using Finset.ext_iff.1 he z
   obtain ⟨e0, c0, e0f0, e0f1⟩ := h5 C0 h0 f0 m0.2 f1 m1.1 ht
   obtain ⟨e1, c1, e1f1, e1f2⟩ := h5 C₁ h1 f1 m1.2 f2 m2.1 ho
   obtain ⟨e2, c2, e2f2, e2f0⟩ := h5 C₂ h2 f2 m2.2 f0 m0.1 u9
   have q : ∀ {X Y : Finset E} {x z : E}, X ∩ Y = {x} → z ∈ X → z ∈ Y → z = x := fun hi hx hy =>
     mem_singleton.1 (by have hm := mem_inter.2 ⟨hx, hy⟩; rwa [hi] at hm)
   let toE : Bool × Fin 3 → E
     | (true, 0) => f0 | (true, 1) => f1 | (true, 2) => f2
     | (false, 0) => e0 | (false, 1) => e1 | (false, 2) => e2
   have h6 : ({f0, f1, f2, e0, e1, e2} : Finset E).card = 6 := by
     have hw : e0 ∈ C0 := by simp [c0]
     have u0 : e1 ∈ C₁ := by simp [c1]
     have u1 : e2 ∈ C₂ := by simp [c2]
     rw [card_insert_of_notMem (by
        simp [ht, u9.symm, e0f0.symm, e2f0.symm,
         show f0 ≠ e1 from fun h => ht (q hf1 m0.2 (h ▸ u0))]),
       card_insert_of_notMem (by
        simp [ho, e0f1.symm, e1f1.symm, show f1 ≠ e2 from fun h => ho (q hf2 m1.2 (h ▸ u1))]),
       card_insert_of_notMem (by
        simp [e1f2.symm, e2f2.symm, show f2 ≠ e0 from fun h => ho.symm (q hf1 (h ▸ hw) m2.1)]),
       card_insert_of_notMem (by
        simp [show e0 ≠ e1 from fun h => e0f1 (q hf1 hw (h ▸ u0)),
         show e0 ≠ e2 from fun h => e0f0 (q hf0 (h ▸ u1) hw)]),
       card_insert_of_notMem (by simp [show e1 ≠ e2 from fun h => e1f2 (q hf2 u0 (h ▸ u1))]),
       card_singleton]
   have u2 : univ.image toE = univ := eq_univ_of_card _ (by
     rw [show univ.image toE = {f0, f1, f2, e0, e1, e2} by
       ext z; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
       exact ⟨fun ⟨⟨b, ⟨k, hk⟩⟩, he⟩ => by
          rw [← he]; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
            cases b <;> simp [toE],
         by
           rintro (rfl | rfl | rfl | rfl | rfl | rfl)
           exacts [⟨(true, 0), rfl⟩, ⟨(true, 1), rfl⟩, ⟨(true, 2), rfl⟩,
             ⟨(false, 0), rfl⟩, ⟨(false, 1), rfl⟩, ⟨(false, 2), rfl⟩]⟩, h6, hE])
   let φ := ofBijective toE ((Fintype.bijective_iff_surjective_and_card toE).2
     ⟨fun z => by obtain ⟨p, _, rfl⟩ := mem_image.1 (u2.symm ▸ mem_univ z); exact ⟨p, rfl⟩,
      by rw [qe, hE]⟩)
   refine ⟨φ, fun ⟨k, hk⟩ => by
       rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
       · change _ = C0; rw [c0]; ext z; simp [z9, q7, φ, toE]
       · change _ = C₁; rw [c1]; ext z; simp [z9, q7, φ, toE]
       · change _ = C₂; rw [c2]; ext z; simp [z9, q7, φ, toE],
     fun A hA a0 a1 a2 => ?_⟩
   have u3 : ∀ {f : E} {X Y : Finset E}, X ∈ T → Y ∈ T → A ≠ X → A ≠ Y →
       f ∈ X → f ∈ Y → (X ∪ Y).card = 5 → f ∉ A := fun {f X Y} hX hY aX aY fX fY hh un => by
     have hg : ∀ Z ∈ T, A ≠ Z → f ∈ Z → ∀ z ∈ A, z ∈ Z → z = f := fun Z hZ aZ fZ z zA zZ =>
       of_not_not fun uo => not_lt_of_ge (h9 A hA Z hZ aZ) (one_lt_card.2
         ⟨z, mem_inter.2 ⟨zA, zZ⟩, f, mem_inter.2 ⟨un, fZ⟩, uo⟩)
     have hle := card_le_card (s := A) (t := insert f (univ \ (X ∪ Y))) fun z zA =>
       if hz : z ∈ X ∪ Y then ((mem_union.1 hz).elim
         (hg X hX aX fX z zA) (hg Y hY aY fY z zA)).symm ▸ mem_insert_self f _
       else mem_insert_of_mem (mem_sdiff.2 ⟨mem_univ z, hz⟩)
     have := (hle.trans (card_insert_le _ _))
     rw [card_sdiff_of_subset (subset_univ _), card_univ, hE, hh, (w A hA).1] at this; omega
   have hh : ∀ {X Y : Finset E}, X ∈ T → Y ∈ T → X ≠ Y → (X ∪ Y).card = 5 := fun {X Y} hX hY up =>
     by
     have := card_union_add_card_inter X Y
     rw [(w _ hX).1, (w _ hY).1, hl hdj _ hX _ hY up] at this; omega
   have uj := u3 h2 h0 a2 a0 m0.1 m0.2 (hh h2 h0 h02.symm)
   have uk := u3 h0 h1 a0 a1 m1.1 m1.2 (hh h0 h1 h01)
   have ul := u3 h1 h2 a1 a2 m2.1 m2.2 (hh h1 h2 h12)
   have u4 : A ⊆ (rimEdges 3).map φ.toEmbedding := fun z zA => by
     obtain ⟨⟨b, i⟩, rfl⟩ := φ.surjective z; cases b; · exact mem_map_of_mem _ (by simp [rimEdges])
     rcases i with ⟨k, hk⟩
     rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
     exacts [(uj zA).elim, (uk zA).elim, (ul zA).elim]
   exact eq_of_subset_of_card_le u4 (by rw [card_map, qz, (w A hA).1])
 have ua : ∀ B, B ∈ M.bases ↔ B.card = 3 ∧ B ∉ T := fun B =>
   ⟨fun h => ⟨(q4 M h).trans hr, fun hT => (mem_filter.1 hT).2 h⟩,
    fun ⟨hc, hT⟩ => of_not_not fun hn =>
      hT (mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ B, hc⟩, hn⟩)⟩
 have hj : 3 ≤ T.card → ∃ C0 ∈ T, ∃ C₁ ∈ T, ∃ C₂ ∈ T, C0 ≠ C₁ ∧ C₁ ≠ C₂ ∧ C0 ≠ C₂ := fun h3 => by
   obtain ⟨C0, h0⟩ := card_pos.1 (by omega : 0 < T.card)
   obtain ⟨C₁, h1⟩ := card_pos.1 (show 0 < (T.erase C0).card by
     rw [card_erase_of_mem h0]; omega)
   obtain ⟨C₂, h2⟩ := card_pos.1 (show 0 < ((T.erase C0).erase C₁).card by
     rw [card_erase_of_mem h1, card_erase_of_mem h0]; omega)
   exact ⟨C0, h0, C₁, mem_of_mem_erase h1, C₂,
     mem_of_mem_erase (mem_of_mem_erase h2), (ne_of_mem_erase h1).symm,
     (ne_of_mem_erase h2).symm, (ne_of_mem_erase (mem_of_mem_erase h2)).symm⟩
 have l : 3 ≤ 3 := le_rfl; refine ⟨by omega, fun h6 => ?_, fun h7 => ?_⟩
 · have hdj : Disjoint T Tc := Finset.disjoint_iff_inter_eq_empty.2 (card_eq_zero.1
     (by have := card_union_add_card_inter T Tc; omega))
   obtain ⟨C0, h0, C₁, h1, C₂, h2, h01, h12, h02⟩ := hj (by omega)
   obtain ⟨C3, h3e⟩ := card_eq_one.1 (show (((T.erase C0).erase C₁).erase C₂).card = 1 by
     rw [card_erase_of_mem (mem_erase.2 ⟨h12.symm, mem_erase.2 ⟨h02.symm, h2⟩⟩),
       card_erase_of_mem (mem_erase.2 ⟨h01.symm, h1⟩),
       card_erase_of_mem h0]; omega)
   have m3 := h3e ▸ mem_singleton_self C3
   have m3' := mem_of_mem_erase m3; have m3'' := mem_of_mem_erase m3'
   obtain ⟨φ, hmt, hmr⟩ := c C0 h0 C₁ h1 C₂ h2 h01 h12 h02 hdj
   have ub := hmr C3 (mem_of_mem_erase m3'') (ne_of_mem_erase m3'')
     (ne_of_mem_erase m3') (ne_of_mem_erase m3)
   have hTe : T = {C0, C₁, C₂, C3} := (eq_of_subset_of_card_le (fun A hA => by
               simp only [mem_insert, mem_singleton] at hA; rcases hA with rfl | rfl | rfl | rfl
               exacts [h0, h1, h2, mem_of_mem_erase m3''])
     (by rw [show T.card = 4 by omega, card_insert_of_notMem (by
            simp [h01, h02, (ne_of_mem_erase m3'').symm]),
          card_insert_of_notMem (by simp [h12, (ne_of_mem_erase m3').symm]),
          card_insert_of_notMem (by simp [(ne_of_mem_erase m3).symm]),
          card_singleton])).symm
   refine gp ⟨φ, fun B => ?_⟩
   rw [ua, card_map, hTe]; refine ⟨fun hB => ⟨(q4 _ hB).trans (qa 3 l), ?_⟩, fun ⟨hc, hn⟩ => ?_⟩
   · simp only [mem_insert, mem_singleton]
     change ¬ (_ = ![C0, C₁, C₂] 0 ∨ _ = ![C0, C₁, C₂] 1 ∨ _ = ![C0, C₁, C₂] 2 ∨ _)
     rw [← hmt 0, ← hmt 1, ← hmt 2]; simp only [ub, (map_injective φ.toEmbedding).eq_iff, not_or]
     exact ⟨fun h => k9 3 l 0 ⟨B, hB, h.symm ▸ Subset.rfl⟩,
       fun h => k9 3 l 1 ⟨B, hB, h.symm ▸ Subset.rfl⟩,
       fun h => k9 3 l 2 ⟨B, hB, h.symm ▸ Subset.rfl⟩,
       fun h => k5 3 l (h ▸ hB)⟩
   · by_contra hnb
     rcases (zo 3 l B).1 ⟨hc, qq (zl 3 l) hc fun ⟨A, hA, hBA⟩ => hnb (eq_of_subset_of_card_le hBA
          (by rw [hc, q4 _ hA, qa]) ▸ hA)⟩ with ⟨i, rfl⟩ | ⟨_, rfl⟩
     · rcases i with ⟨k, hk⟩
       rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
       exacts [hn (by rw [show (⟨0, hk⟩ : Fin 3) = 0 from rfl, hmt 0]; simp),
         hn (by rw [show (⟨1, hk⟩ : Fin 3) = 1 from rfl, hmt 1]; simp),
         hn (by rw [show (⟨2, hk⟩ : Fin 3) = 2 from rfl, hmt 2]; simp)]
     · exact hn (by simp [ub])
 · have hdj : Disjoint T Tc := disjoint_left.2 fun A hA uq => by
     obtain ⟨A', hA', he⟩ := mem_image.1 uq; have h8 : A ≠ A' := fun h => by
       subst h; obtain ⟨z, hz⟩ := card_pos.1 (by rw [(w A hA).1]; omega)
       exact (mem_sdiff.1 (he ▸ hz)).2 hz
     obtain ⟨A3, hA3⟩ := zn (s := {A, A'}) (t := T) (by rw [card_pair h8]; omega)
     obtain ⟨h3T, h3n⟩ := mem_sdiff.1 hA3; simp only [mem_insert, mem_singleton, not_or] at h3n
     have := h9 A3 h3T A hA h3n.1; have := h9 A3 h3T A' hA' h3n.2
     have hp : (A3 ∩ A).card + (A3 ∩ A').card = 3 := by
       have hs' := card_sdiff_add_card_inter A3 A'
       rwa [show A3 \ A' = A3 ∩ A by ext z; simp [← he, and_comm], (w A3 h3T).1] at hs'
     omega
   rw [card_union_of_disjoint hdj, hq] at ui
   obtain ⟨C0, h0, C₁, h1, C₂, h2, h01, h12, h02⟩ := hj (by omega)
   obtain ⟨φ, hmt, _⟩ := c C0 h0 C₁ h1 C₂ h2 h01 h12 h02 hdj
   have hTe : T = {C0, C₁, C₂} := (eq_of_subset_of_card_le (fun A hA => by
               simp only [mem_insert, mem_singleton] at hA
               rcases hA with rfl | rfl | rfl <;> assumption)
     (by rw [show T.card = 3 by omega, card_insert_of_notMem (by simp [h01, h02]),
          card_insert_of_notMem (by simp [h12]), card_singleton])).symm
   refine gp ⟨φ, fun B => ?_⟩
   rw [ua, card_map, hTe]; refine ⟨fun hB => ⟨(q4 _ hB).trans (qy 3 l), ?_⟩, fun ⟨hc, hn⟩ => ?_⟩
   · simp only [mem_insert, mem_singleton]
     change ¬ (_ = ![C0, C₁, C₂] 0 ∨ _ = ![C0, C₁, C₂] 1 ∨ _ = ![C0, C₁, C₂] 2)
     rw [← hmt 0, ← hmt 1, ← hmt 2]; simp only [(map_injective φ.toEmbedding).eq_iff, not_or]
     have u5 : ∀ i : Fin 3, B ≠ z9 3 i := fun i hi =>
       (((zf 3 l _).2 ⟨i, rfl⟩).2).1 ⟨B, hB, hi ▸ Subset.rfl⟩
     exact ⟨u5 0, u5 1, u5 2⟩
   · by_contra hnb
     obtain ⟨⟨k, hk⟩, rfl⟩ := (zf 3 l B).1 ⟨hc, qq
       (jp 3 l) hc fun ⟨A, hA, hBA⟩ => hnb (eq_of_subset_of_card_le hBA
         (by rw [hc, q4 _ hA, qy]) ▸ hA)⟩
     rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
     exacts [hn (by rw [show (⟨0, hk⟩ : Fin 3) = 0 from rfl, hmt 0]; simp),
       hn (by rw [show (⟨1, hk⟩ : Fin 3) = 1 from rfl, hmt 1]; simp),
       hn (by rw [show (⟨2, hk⟩ : Fin 3) = 2 from rfl, hmt 2]; simp)]
end

/-! ### Four-Fan Induction, Sub-`2^r` Rigidity, and Conjecture 6.6 -/

section
variable {E : Type*} [DecidableEq E] [Fintype E]
private theorem j2 (M : FinMatroid E) (hpos : 0 < M.bcCount) (e : E) : M.IsIndep {e} := by
 obtain ⟨B, hB⟩ := (zh M).1 hpos; obtain ⟨h1, h2⟩ := mem_filter.1 hB
 exact if he : e ∈ B then ⟨B, h1, singleton_subset_iff.2 he⟩
  else ⟨univ \ B, h2, singleton_subset_iff.2 (mem_sdiff.2 ⟨mem_univ e, he⟩)⟩
private theorem g4 {s : ℕ}
  (w : ∀ t, 3 ≤ t → t ≤ s → ∀ {F : Type} [DecidableEq F] [Fintype F] (N : FinMatroid F),
   N.rank = t → Fintype.card F = 2 * t → 0 < N.bcCount →
   N.IsSimple → N.IsCosimple → 2 ^ t - 2 ≤ N.bcCount) :
  ∀ t, 2 ≤ t → t ≤ s → ∀ {F : Type} [DecidableEq F] [Fintype F] (N : FinMatroid F),
   N.rank = t → Fintype.card F = 2 * t → 0 < N.bcCount →
   (N.IsSimple ∨ N.IsCosimple) → 3 * 2 ^ (t - 2) ≤ N.bcCount := by
 intro t ht h9; induction t with
 | zero => omega
 | succ m ih =>
  intro F _ _ N l hF hpos hor; by_cases h5 : m = 1; · subst h5; rw [(ke N l hF hor).1]; norm_num
  have c : ∀ {G : Type} [DecidableEq G] [Fintype G] (K : FinMatroid G),
     K.rank = m + 1 → Fintype.card G = 2 * (m + 1) → 0 < K.bcCount → K.IsCosimple →
     3 * 2 ^ (m - 1) ≤ K.bcCount := fun K h3 hG o q => by
   by_cases h2 : K.IsSimple
   · have := w (m + 1) (by omega) h9 K h3 hG o h2 q
     have : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
      rw [show m + 1 = m - 1 + 2 by omega, pow_add]; ring
     have : 2 ≤ 2 ^ (m - 1) := le_trans (by norm_num : 2 ≤ 2 ^ 1)
      (pow_le_pow_right (by omega) (by omega)); omega
   · obtain ⟨C, hCc, hClt⟩ : ∃ C, K.IsCircuit C ∧ C.card < 3 := of_not_not
      fun h => h2 fun C hC => Nat.le_of_not_lt fun h7 => h ⟨C, hC, h7⟩
     have h0 := card_pos.2 (ky K hCc); have h1 : C.card ≠ 1 := fun h => by
      obtain ⟨e, rfl⟩ := card_eq_one.1 h; exact hCc.1 (j2 K o e)
     obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (by omega : C.card = 2)
     have hp := kx K (by omega) hxy hCc
     have h6 := ih (by omega) (by omega) (K.cdMinor x y)
      (by rw [jf K hxy (j2 K o x) (qc K q x y), h3]; omega)
      (by have := qp hxy; omega) (by omega)
      (inr (fr K q hxy hCc))
     rw [hp, show m - 1 = m - 2 + 1 by omega, pow_succ]; omega
  exact hor.elim (fun h8 => (ki N) ▸ c N.dual (by rw [gx, hF, l]; omega)
   hF ((ki N).symm ▸ hpos) (zj N h8)) (c N l hF hpos)
private theorem kr (M : FinMatroid E) (hs : M.IsSimple) (hcs : M.IsCosimple) {x y : E} (hxy : x ≠ y)
  (w : ¬ (M.cdMinor x y).IsSimple) :
  ∃ p q : E, p ≠ q ∧ p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y ∧ M.IsCircuit {x, p, q} := by
 obtain ⟨C, hCc, hlt⟩ : ∃ C, (M.cdMinor x y).IsCircuit C ∧ C.card < 3 := of_not_not
  fun h => w fun C hC => Nat.le_of_not_lt fun hl => h ⟨C, hC, hl⟩
 have h0 := card_pos.2 (ky _ hCc); have hl := (je M hxy (q5 M hs x)
  (qc M hcs x y) hCc).resolve_left fun h1 => by
   have := hs _ h1; rw [card_image_of_injective _ Subtype.val_injective] at this; omega
 have t : C.card = 2 := by
  have := (hs _ hl).trans (card_insert_le _ _)
  rw [card_image_of_injective _ Subtype.val_injective] at this; omega
 obtain ⟨wp, wq, hne, rfl⟩ := card_eq_two.1 t
 exact ⟨wp.1, wq.1, fun h => hne (Subtype.ext h), wp.2.1, wp.2.2, wq.2.1, wq.2.2,
  by convert hl using 1; ext z; simp⟩
private theorem jn (M : FinMatroid E) (hs : M.IsSimple) (hcs : M.IsCosimple) {x y : E} (hxy : x ≠ y)
  (w : ¬ (M.cdMinor x y).IsCosimple) :
  ∃ p q : E, p ≠ q ∧ p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y ∧ M.IsCocircuit {y, p, q} := by
 obtain ⟨p, q, hpq, hpy, hpx, hqy, hqx, hK⟩ := kr M.dual hcs
  (zj M hs) hxy.symm fun h => w fun K hK => by
   let sw : {z : E // z ≠ x ∧ z ≠ y} ≃ {z : E // z ≠ y ∧ z ≠ x} :=
    subtypeEquivRight fun _ => and_comm
   have := h _ ((k3 sw (kf M hxy (q5 M hs x) (qc M hcs x y) (q5 M.dual hcs y)
    (qc M.dual (zj M hs) y x)) K).1 hK)
   rwa [card_map] at this
 exact ⟨p, q, hpq, hpx, hpy, hqx, hqy, hK⟩
private theorem co
  (M : FinMatroid E) {r : ℕ} (hr : 4 ≤ r) (hMr : M.rank = r) (hE : Fintype.card E = 2 * r)
  (hs : M.IsSimple) (hcs : M.IsCosimple)
  {a b c d : E} (t : a ≠ b) (h3 : a ≠ c) (h7 : a ≠ d)
  (h2 : b ≠ c) (h8 : b ≠ d) (h9 : c ≠ d) (ha : M.IsCocircuit {b, c, d}) :
  (M.cdMinor a b).bcCount =
    2 * ((M.cdMinor b c).cdMinor ⟨a, t, h3⟩ ⟨d, h8.symm, h9.symm⟩).bcCount := by
 let wa : {z : E // z ≠ b ∧ z ≠ c} := ⟨a, t, h3⟩
 let wd : {z : E // z ≠ b ∧ z ≠ c} := ⟨d, h8.symm, h9.symm⟩
 let wc : {z : E // z ≠ a ∧ z ≠ b} := ⟨c, h3.symm, h2.symm⟩
 let wd' : {z : E // z ≠ a ∧ z ≠ b} := ⟨d, h7.symm, h8.symm⟩
 have l : wd' ≠ wc := fun h => h9.symm (congrArg Subtype.val h)
 have h0 : ∀ {x y : E} (hxy : x ≠ y) (w : {z : E // z ≠ x ∧ z ≠ y}),
    ¬ (M.cdMinor x y).IsCocircuit {w} := fun hxy w h1 => by
  rcases jq M hxy (q5 M hs _) (qc M hcs _ _) (q5 M.dual hcs _) (qc M.dual (zj M hs) _ _) h1
    with hl | hl
  · have := hcs _ hl; simp at this
  · have := (hcs _ hl).trans (card_insert_le _ _); simp at this
 have o : ∀ {x y : E} (hxy : x ≠ y) (w : {z : E // z ≠ x ∧ z ≠ y}),
    (M.cdMinor x y).IsIndep {w} := fun {x y} hxy w => by
  rw [ks M hxy (q5 M hs x) (qc M hcs x y)]; by_contra hd; obtain ⟨C, hCS, hCc⟩ := zg M hd
  have hc := (hs C hCc).trans ((card_le_card hCS).trans (card_insert_le _ _))
  rw [image_singleton, card_singleton] at hc; omega
 have hb : (M.cdMinor a b).IsCocircuit {wd', wc} := ⟨fun ⟨Bd, hg, h6⟩ => ha.1
  ⟨_, (qg M.dual t.symm (q5 M.dual hcs b) (qc M.dual (zj M hs) b a) _).1 ((kf M t
      (q5 M hs a) (qc M hcs a b)
      (q5 M.dual hcs b) (qc M.dual (zj M hs) b a)
      Bd).1 hg), fun z hz => by
    simp only [mem_insert, mem_singleton] at hz; rcases hz with h | h | h <;> rw [h]
    · exact mem_insert_self b _
    · exact mem_insert_of_mem (mem_image.2
       ⟨⟨c, h2.symm, h3.symm⟩, mem_map.2 ⟨wc, h6 (by simp), rfl⟩, rfl⟩)
    · exact mem_insert_of_mem (mem_image.2
       ⟨⟨d, h8.symm, h7.symm⟩, mem_map.2 ⟨wd', h6 (by simp), rfl⟩, rfl⟩)⟩,
  fun w hw => by
    obtain ⟨u, hu⟩ := card_eq_one.1 (show (({wd', wc} : Finset _).erase w).card = 1 by
      rw [card_erase_of_mem hw, card_pair l])
    by_contra hd; exact h0 t u ⟨hu ▸ hd, fun z hz => by
      rw [mem_singleton.1 hz, erase_singleton]; exact zz _⟩⟩
 have h5 : (M.cdMinor a b).rank = r - 1 := by
  rw [jf M t (q5 M hs a) (qc M hcs a b), hMr]
 rw [gj (M.cdMinor a b) (by rw [qp t, hE, h5]; omega) (by omega) l hb]
 refine congrArg (2 * ·) (qi ⟨{
  toFun := fun ⟨⟨z, za, zb⟩, zd, zc⟩ => ⟨⟨z, zb, fun h => zc (Subtype.ext h)⟩,
    fun h => za (congrArg Subtype.val h), fun h => zd (Subtype.ext (show z = d from congrArg
      Subtype.val h))⟩
  invFun := fun ⟨⟨z, zb, zc⟩, za, zd⟩ => ⟨⟨z, fun h => za (Subtype.ext h), zb⟩,
    fun h => zd (Subtype.ext (show z = d from congrArg Subtype.val h)), fun h => zc (congrArg
      Subtype.val h)⟩
  left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ => Subtype.ext (Subtype.ext rfl)
  right_inv := fun ⟨⟨_, _, _⟩, _, _⟩ => Subtype.ext (Subtype.ext rfl) }, fun A => ?_⟩)
 rw [qr _ l (o t wd') (h0 t wc), qg M t (q5 M hs a) (qc M hcs a b),
  qr _ (fun h => h7 (congrArg Subtype.val h)) (o h2 wa) (h0 h2 wd),
  qg M h2 (q5 M hs b) (qc M hcs b c)]
 let X := insert a ((A.image Subtype.val).image Subtype.val)
 have hn : ∀ u : E, u ≠ a → (∀ w ∈ A, w.1.1 ≠ u) → u ∉ X := fun u hu hw hm => by
  rcases mem_insert.1 hm with rfl | hm'; · exact hu rfl
  obtain ⟨_, h1, rfl⟩ := mem_image.1 hm'; obtain ⟨w, hwA, rfl⟩ := mem_image.1 h1; exact hw w hwA rfl
 rw [show insert a ((insert wd' (A.image Subtype.val)).image Subtype.val) = insert d X by
      simp [X, wd', image_insert, insert_comm],
  show insert b ((insert wa ((A.map _).image Subtype.val)).image Subtype.val) = insert b X by
    rw [image_insert]; exact congrArg (insert b ·) (congrArg (insert a ·) (Finset.ext fun z => by
      simp only [mem_image, mem_map, coe_toEmbedding]; exact ⟨fun ⟨_, ⟨_, ⟨u, hu, e1⟩, e2⟩, e3⟩ =>
        ⟨u.1, ⟨u, hu, rfl⟩, (show u.1.1 = _ by rcases u with ⟨⟨_, _, _⟩, _, _⟩; rfl).trans
         ((congrArg (fun q => q.1.1) e1).trans ((congrArg Subtype.val e2).trans e3))⟩,
       fun ⟨_, ⟨u, hu, e1⟩, e2⟩ =>
        ⟨⟨u.1.1, u.1.2.2, fun h => u.2.2 (Subtype.ext h)⟩, ⟨_, ⟨u, hu, rfl⟩, Subtype.ext (by
         rcases u with ⟨⟨_, _, _⟩, _, _⟩; rfl)⟩, (congrArg Subtype.val e1).trans e2⟩⟩))]
 have hf : M.IsCocircuit {c, d, b} := p3c b c d ▸ ha; exact jo M h9 h2.symm (p3f c d b ▸ hf)
  (hn c h3.symm fun w _ h => w.2.2 (Subtype.ext h))
  (hn d h7.symm fun w _ h => w.2.1 (Subtype.ext h)) (hn b t.symm fun w _ => w.1.2.2)
private theorem z8 (M : FinMatroid E) {a b c : E} {S : Finset E} (hT : M.IsCircuit {a, b, c})
  (hb : b ∈ S) (hc : c ∈ S) : M.rk (insert a S) = M.rk S :=
 z3 M hT (mem_insert_self a _) fun z hz => by
  have h1 := ne_of_mem_erase hz; have h2 := mem_of_mem_erase hz
  simp only [mem_insert, mem_singleton] at h2
  rcases h2 with rfl | rfl | rfl; exacts [(h1 rfl).elim, hb, hc]
private theorem gy (isWhirl : Bool) {r : ℕ} (hr : 4 ≤ r) (M : FinMatroid E)
  (hMr : M.rank = r) (hE : Fintype.card E = 2 * r) (hs : M.IsSimple) (hcs : M.IsCosimple)
  {a b c d u v : E}
  (ht : a ≠ b) (hy : a ≠ c) (hg : a ≠ d) (hav : a ≠ v) (u7 : a ≠ u)
  (hbc : b ≠ c) (u0 : b ≠ d) (u8 : b ≠ v) (ug : b ≠ u)
  (u1 : c ≠ d) (uh : c ≠ v) (u9 : c ≠ u) (hdv : d ≠ v) (ua : d ≠ u)
  (ui : M.IsCircuit {a, b, c}) (ub : M.IsCocircuit {b, c, d})
  (uj : M.IsCircuit {c, d, v}) (uo : M.IsCocircuit {u, a, b})
  (ho : (M.cdMinor a b).bcCount ≤ 2 ^ (r - 2) + 1)
  (hiso : IsMatroidIso (M.cdMinor b c)
    (if isWhirl then whirlMatroid (r - 1) (by omega) else wheelMatroid (r - 1) (by omega))) :
  IsMatroidIso M (if isWhirl then whirlMatroid r (by omega) else wheelMatroid r (by omega)) := by
 obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
 have h6 : 3 ≤ s := by omega
 let Ws := if isWhirl then whirlMatroid s h6 else wheelMatroid s h6
 have l : Ws.IsSimple := by cases isWhirl; exacts [zl s h6, jp s h6]
 have o : Ws.IsCosimple := by
  cases isWhirl; exacts [ka s h6, gz s h6]
 let wa : {z : E // z ≠ b ∧ z ≠ c} := ⟨a, ht, hy⟩
 let wd : {z : E // z ≠ b ∧ z ≠ c} := ⟨d, u0.symm, u1.symm⟩
 let wv : {z : E // z ≠ b ∧ z ≠ c} := ⟨v, u8.symm, uh.symm⟩
 let wu : {z : E // z ≠ b ∧ z ≠ c} := ⟨u, ug.symm, u9.symm⟩
 have hh : ∀ (N : FinMatroid E) {x y p q t : E}, x ≠ p → x ≠ q → x ≠ t → p ≠ q → p ≠ t → q ≠ t →
    N.IsCircuit {y, q, t} → N.IsCircuit {x, p, y} → ¬ N.IsIndep {x, p, q, t} :=
  fun N {x y p q t} xp xq xt pq pt qt C1 C2 hi => by
    have hc : ({x, p, q, t} : Finset E).card = 4 := by
      rw [card_insert_of_notMem (by simp [xp, xq, xt]), card_insert_of_notMem (by simp [pq, pt]),
        card_insert_of_notMem (by simp [qt]), card_singleton]
    have h1 := ((q3 N _).1 hi).trans hc
    have h2 := zw N (insert_subset_insert x (subset_insert y {p, q, t}))
    rw [z8 N (S := insert y {p, q, t}) C2 (by simp) (by simp), z8 N C1 (by simp) (by simp)] at h2
    have h3 := (kz N {p, q, t}).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1))
    simp at h3; omega
 have uc : (M.cdMinor b c).IsCircuit {wa, wd, wv} := by
  refine qq (jc hiso l) (by
    rw [card_insert_of_notMem (by simp [wa, wd, wv, Subtype.ext_iff, hg, hav]),
      card_insert_of_notMem (by simp [wd, wv, Subtype.ext_iff, hdv]),
      card_singleton]) ?_
  rw [ks M hbc (q5 M hs b) (qc M hcs b c)]
  simpa [image_insert, wa, wd, wv] using hh M ht.symm u0 u8 hg hav hdv uj
    (p3s b c a ▸ p3c a b c ▸ ui)
 have ud : (M.cdMinor b c).IsCocircuit {wu, wa, wd} := by
  refine qq (ca hiso o) (by
    rw [card_insert_of_notMem (by simp [wu, wa, wd, Subtype.ext_iff, u7.symm, ua.symm]),
      card_insert_of_notMem (by simp [wa, wd, Subtype.ext_iff, hg]),
      card_singleton]) fun ⟨Bd, us, hq⟩ =>
    hh M.dual u1 u9 hy.symm ua hg.symm u7.symm (p3c a b u ▸ p3c u a b ▸ uo) (p3c b c d ▸ ub)
      ⟨_, (qg M.dual hbc.symm (q5 M.dual hcs c) (qc M.dual (zj M hs) c b) _).1 ((kf M hbc
          (q5 M hs b) (qc M hcs b c)
          (q5 M.dual hcs c) (qc M.dual (zj M hs) c b)
          Bd).1 us), fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with h | h | h | h <;> rw [h]
        · exact mem_insert_self c _
        · exact mem_insert_of_mem (mem_image.2
            ⟨⟨d, u1.symm, u0.symm⟩, mem_map.2 ⟨wd, hq (by simp), rfl⟩, rfl⟩)
        · exact mem_insert_of_mem (mem_image.2
            ⟨⟨u, u9.symm, ug.symm⟩, mem_map.2 ⟨wu, hq (by simp), rfl⟩, rfl⟩)
        · exact mem_insert_of_mem (mem_image.2
            ⟨⟨a, hy, ht⟩, mem_map.2 ⟨wa, hq (by simp), rfl⟩, rfl⟩)⟩
 let f0 : Bool × Fin s := (true, ⟨0, by omega⟩)
 let e0 : Bool × Fin s := (false, ⟨0, by omega⟩)
 let f1 : Bool × Fin s := (true, ⟨1, by omega⟩)
 have h8 : f0 ≠ e0 := by simp [f0, e0]
 have u2 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
 have h7 : ¬ (isWhirl = false ∧ s = 3) →
    ¬ (2 * (Ws.cdMinor e0 f0).bcCount ≤ 2 ^ (s - 1) + 1) := fun u5 uf => by
  by_cases hs_eq : s = 3
  · have uk : isWhirl = true := by cases isWhirl; exacts [(u5 ⟨rfl, hs_eq⟩).elim, rfl]
    have up : (Ws.cdMinor e0 f0).IsSimple := by
      by_contra uq; obtain ⟨p, q, hpq, hpe, hpf, hqe, hqf, hC3⟩ := kr Ws l o h8.symm uq
      simp only [Ws, uk, ↓reduceIte] at hC3; obtain ⟨i, hi⟩ := (zf s h6 _).1 ⟨by
        rw [card_insert_of_notMem (by simp [hpe.symm, hqe.symm]),
          card_insert_of_notMem (by simp [hpq]), card_singleton], hC3⟩
      have he := hi ▸ mem_insert_self e0 _
      simp only [z9, e0, mem_insert, mem_singleton, Prod.mk.injEq,
        reduceCtorEq, false_and, true_and, false_or, or_false] at he; subst he
      have hf : f0 ∈ ({e0, p, q} : Finset _) := hi.symm ▸ mem_insert_self f0 _
      simp [h8, hpf.symm, hqf.symm] at hf
    have h3 := (ke (Ws.cdMinor e0 f0) (by
      rw [jf Ws h8.symm (q5 Ws l e0) (qc Ws o e0 f0)]; simp [Ws, uk, qy, hs_eq])
      (by have := qp h8.symm; rw [qe] at this; omega)
      (inl up)).1
    rw [h3, hs_eq] at uf; omega
  · obtain ⟨m, hm⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    have u6 : 3 ≤ m := by omega
    subst hm; have hbc : (Ws.cdMinor e0 f0).bcCount = if isWhirl then 2 ^ m - 1 else 2 ^ m - 2 := by
      obtain ⟨ψ, _, hψm⟩ := fc isWhirl u6; rw [qi ⟨ψ, hψm⟩]
      cases isWhirl; exacts [wheel_bcCount m u6, whirl_bcCount m u6]
    have : 8 ≤ 2 ^ m := le_trans (by norm_num : 8 ≤ 2 ^ 3) (pow_le_pow_right (by omega) u6)
    rw [hbc, show m + 1 - 1 = m by omega] at uf; cases isWhirl <;> simp at uf <;> omega
 have h5 : ∀ {α : Bool × Fin s ≃ Bool × Fin s} {ψ : Bool × Fin s ≃ {z : E // z ≠ b ∧ z ≠ c}},
    (∀ A, A ∈ Ws.bases ↔ A.map α.toEmbedding ∈ Ws.bases) →
    (∀ A, A ∈ Ws.bases ↔ A.map ψ.toEmbedding ∈ (M.cdMinor b c).bases) →
    ∀ A, A ∈ Ws.bases ↔ A.map (α.trans ψ).toEmbedding ∈ (M.cdMinor b c).bases :=
  fun hα hψ A => (hα A).trans ((hψ _).trans (by rw [Finset.map_map]; rfl))
 have h9 : ∀ (ψ : Bool × Fin s ≃ {z : E // z ≠ b ∧ z ≠ c}),
    (∀ A, A ∈ Ws.bases ↔ A.map ψ.toEmbedding ∈ (M.cdMinor b c).bases) →
    ∀ i : Fin s, ({ψ.symm wa, ψ.symm wd, ψ.symm wv} : Finset _) = z9 s i →
    ∃ φ : Bool × Fin s ≃ {z : E // z ≠ b ∧ z ≠ c},
      (∀ A, A ∈ Ws.bases ↔ A.map φ.toEmbedding ∈ (M.cdMinor b c).bases) ∧
      φ f0 = wa ∧ φ e0 = wd ∧ φ f1 = wv := by
  intro ψ hψ i hi; let σ := (zp s i).symm; let ψ₁ := σ.trans ψ; have hψ₁ := h5 (ce isWhirl h6 i) hψ
  have hσ0 : σ f0 = (true, i) := Prod.ext rfl (Fin.ext (by simp [σ, zp, f0, mod_eq_of_lt i.2]))
  have hσe : σ e0 = (false, i) := Prod.ext rfl (Fin.ext (by simp [σ, zp, e0, mod_eq_of_lt i.2]))
  have hσ1 : σ f1 = (true, q7 i) := Prod.ext rfl (Fin.ext (by
    change (1 + i.1) % s = (i.1 + 1) % s; rw [add_comm]))
  have hb : ({ψ₁.symm wa, ψ₁.symm wd, ψ₁.symm wv} : Finset _) = {f0, e0, f1} := by
    ext z; have hz := Finset.ext_iff.1 hi (σ z)
    simpa only [mem_insert, mem_singleton, z9, ← hσ0, ← hσe, ← hσ1,
      σ.injective.eq_iff, ψ₁, Equiv.symm_trans_apply, symm_symm,
      Equiv.eq_symm_apply] using hz
  let ρ := qv s h6; let ψ₂ := ρ.trans ψ₁
  have hψ₂ := h5 (fun A => by
    cases isWhirl; exacts [jj s h6 A, jk s h6 A]) hψ₁
  have hρ0 : ρ f0 = f1 := Prod.ext rfl (Fin.ext (by
    change (s + 1 - 0) % s = 1
    rw [show s + 1 - 0 = 1 + s by omega, add_mod_right, mod_eq_of_lt (by omega)]))
  have hρ1 : ρ f1 = f0 := by rw [← hρ0]; exact ρ.left_inv f0
  have hρe : ρ e0 = e0 := by simp [ρ, qv, e0]
  have hl : ∀ (χ : Bool × Fin s ≃ _),
      (∀ A, A ∈ Ws.bases ↔ A.map χ.toEmbedding ∈ (M.cdMinor b c).bases) →
      χ e0 = wa → χ f0 = wd → χ f1 = wv →
      ∃ φ : Bool × Fin s ≃ _, (∀ A, A ∈ Ws.bases ↔ A.map φ.toEmbedding ∈ (M.cdMinor b c).bases) ∧
        φ f0 = wa ∧ φ e0 = wd ∧ φ f1 = wv := fun χ hχ ha hd hv => by
    by_cases hc : isWhirl = false ∧ s = 3
    · obtain ⟨rfl, hs_eq⟩ := hc; subst s
      obtain ⟨τ, hτ, h1, _, _, hp1, hp2, _⟩ := ff 1; have hp : qw (1 : Fin 3) = 0 := Fin.ext rfl
      exact ⟨τ.trans χ, h5 hτ hχ, by change χ (τ (true, 0)) = _; rwa [← hp, hp1],
        by change χ (τ (false, 0)) = _; rwa [← hp, hp2], by change χ (τ (true, 1)) = _; rwa [h1]⟩
    · exfalso; refine h7 hc ?_
      have hiso' : IsMatroidIso (Ws.cdMinor e0 f0) ((M.cdMinor b c).cdMinor wa wd) := ⟨{
           toFun := fun z => ⟨χ z.1, fun h => z.2.1 (χ.injective (h.trans ha.symm)),
             fun h => z.2.2 (χ.injective (h.trans hd.symm))⟩
           invFun := fun w => ⟨χ.symm w.1,
             fun h => w.2.1 ((χ.apply_symm_apply w.1).symm.trans ((congrArg χ h).trans ha)),
             fun h => w.2.2 ((χ.apply_symm_apply w.1).symm.trans ((congrArg χ h).trans hd))⟩
           left_inv := fun z => Subtype.ext (χ.symm_apply_apply z.1)
           right_inv := fun w => Subtype.ext (χ.apply_symm_apply w.1) }, fun A => by
          rw [qg Ws h8.symm (q5 Ws l e0) (qc Ws o e0 f0),
            qg _ (fun h => hg (congrArg Subtype.val h)) (q5 _ (jc hiso l) wa)
              (qc _ (ca hiso o) wa wd), hχ]
          refine Eq.to_iff (congrArg (· ∈ (M.cdMinor b c).bases) (Finset.ext fun z => ?_))
          simp only [mem_map, coe_toEmbedding, mem_insert, mem_image]
          exact ⟨fun ⟨u, hu, he⟩ => hu.elim (fun h => inl (by rw [← he, h, ha]))
              fun ⟨p, hp, hp'⟩ => inr ⟨_, ⟨p, hp, rfl⟩, (congrArg χ hp').trans he⟩,
            fun h => h.elim (fun h => ⟨e0, inl rfl, ha.trans h.symm⟩)
              fun ⟨_, ⟨p, hp, hw⟩, hz⟩ => ⟨p.1, inr ⟨p, hp, rfl⟩,
               (congrArg Subtype.val hw).trans hz⟩⟩⟩
      rw [qi hiso', ← co M hr hMr hE hs hcs ht hy hg hbc u0 u1 ub]; simpa using ho
  have u3 : ∀ (χ : Bool × Fin s ≃ _),
      (∀ A, A ∈ Ws.bases ↔ A.map χ.toEmbedding ∈ (M.cdMinor b c).bases) →
      χ f0 = wa → χ f1 = wd → χ e0 = wv →
      ∃ φ : Bool × Fin s ≃ _, (∀ A, A ∈ Ws.bases ↔ A.map φ.toEmbedding ∈ (M.cdMinor b c).bases) ∧
        φ f0 = wa ∧ φ e0 = wd ∧ φ f1 = wv := fun χ hχ ha hd hv => by
    have hKχ : Ws.IsCocircuit {χ.symm wu, f0, f1} := (k3 χ (fun B => by
      rw [q9, q9, hχ, gq]) _).2
      (show (M.cdMinor b c).IsCocircuit (({χ.symm wu, f0, f1} : Finset _).map χ.toEmbedding) by
        simp only [map_insert, map_singleton, coe_toEmbedding,
          χ.apply_symm_apply, ha, hd]; exact ud)
    have ul : ({χ.symm wu, f0, f1} : Finset _).card = 3 := by
      rw [card_insert_of_notMem (by
          simp only [mem_insert, mem_singleton,
            symm_apply_eq, ha, hd, Subtype.ext_iff, wu, wa, wd, not_or]
          exact ⟨u7.symm, ua.symm⟩),
        card_insert_of_notMem (by simp [u2]), card_singleton]
    have um : ∀ j, ({χ.symm wu, f0, f1} : Finset _) ≠ qo s j := fun j he => by
      have m0 := he ▸ mem_insert_of_mem (mem_insert_self f0 _)
      have m1 := he ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self f1))
      simp only [qo, f0, f1, mem_insert, mem_singleton, Prod.mk.injEq,
        reduceCtorEq, false_and, true_and, false_or, or_false] at m0 m1
      exact u2 (Prod.ext rfl (m0.trans m1.symm))
    have hc : isWhirl = false ∧ s = 3 := by
      cases isWhirl
      · exact ⟨rfl, (((ja s h6 _).1 ⟨ul, hKχ⟩).resolve_left fun ⟨j, hj⟩ => um j hj).1⟩
      · obtain ⟨j, hj⟩ := (km s h6 _).1 ⟨ul, hKχ⟩; exact (um j hj).elim
    obtain ⟨rfl, hs_eq⟩ := hc; subst s; obtain ⟨τ, hτ, h0, hn1, hn2, _, _, _⟩ := ff 0
    have hn : q7 (0 : Fin 3) = 1 := Fin.ext rfl
    exact ⟨τ.trans χ, h5 hτ hχ, by change χ (τ (true, 0)) = _; rwa [h0],
      by change χ (τ (false, 0)) = _; rwa [hn2, hn],
      by change χ (τ (true, 1)) = _; rwa [← hn, hn1]⟩
  have ma : ψ₁.symm wa ∈ ({f0, e0, f1} : Finset _) := hb ▸ by simp
  have md : ψ₁.symm wd ∈ ({f0, e0, f1} : Finset _) := hb ▸ by simp
  have mv : ψ₁.symm wv ∈ ({f0, e0, f1} : Finset _) := hb ▸ by simp
  have ue : ψ₁.symm wa ≠ ψ₁.symm wd := fun h => hg (congrArg Subtype.val (ψ₁.symm.injective h))
  have hav' : ψ₁.symm wv ≠ ψ₁.symm wa := fun h => hav (congrArg Subtype.val (ψ₁.symm.injective
    h.symm))
  have hdv' : ψ₁.symm wv ≠ ψ₁.symm wd := fun h => hdv (congrArg Subtype.val (ψ₁.symm.injective
    h.symm))
  have ap : ∀ {p q}, ψ₁.symm p = q → ψ₁ q = p := fun h => by rw [← h, ψ₁.apply_symm_apply]
  simp only [mem_insert, mem_singleton] at ma md mv
  rcases md with hd | hd | hd <;> rcases ma with ha | ha | ha
  · exact (ue (ha.trans hd.symm)).elim
  · exact hl ψ₁ hψ₁ (ap ha) (ap hd) (ap ((mv.resolve_left (hd ▸ hdv')).resolve_left (ha ▸ hav')))
  · exact u3 ψ₂ hψ₂ (by change ψ₁ (ρ f0) = _; rw [hρ0]; exact ap ha)
      (by change ψ₁ (ρ f1) = _; rw [hρ1]; exact ap hd)
      (by change ψ₁ (ρ e0) = _; rw [hρe]; exact ap ((mv.resolve_left (hd ▸ hdv')).resolve_right (ha
           ▸ hav')))
  · exact ⟨ψ₁, hψ₁, ap ha, ap hd, ap ((mv.resolve_left (ha ▸ hav')).resolve_left (hd ▸ hdv'))⟩
  · exact (ue (ha.trans hd.symm)).elim
  · exact ⟨ψ₂, hψ₂, by change ψ₁ (ρ f0) = _; rw [hρ0]; exact ap ha,
      by change ψ₁ (ρ e0) = _; rw [hρe]; exact ap hd,
      by change ψ₁ (ρ f1) = _; rw [hρ1]; exact ap (mv.resolve_right (not_or.2 ⟨hd ▸ hdv', ha ▸
          hav'⟩))⟩
  · exact u3 ψ₁ hψ₁ (ap ha) (ap hd) (ap ((mv.resolve_left (ha ▸ hav')).resolve_right (hd ▸ hdv')))
  · exact hl ψ₂ hψ₂ (by change ψ₁ (ρ e0) = _; rw [hρe]; exact ap ha)
      (by change ψ₁ (ρ f0) = _; rw [hρ0]; exact ap hd)
      (by change ψ₁ (ρ f1) = _; rw [hρ1]; exact ap (mv.resolve_right (not_or.2 ⟨ha ▸ hav', hd ▸
           hdv'⟩)))
  · exact (ue (ha.trans hd.symm)).elim
 obtain ⟨ψ₀, hψ₀⟩ := gp hiso; have un : Ws.IsCircuit {ψ₀.symm wa, ψ₀.symm wd, ψ₀.symm wv} :=
  (k3 ψ₀ hψ₀ _).2 (by convert uc using 1; ext z; simp)
 have u4 : ({ψ₀.symm wa, ψ₀.symm wd, ψ₀.symm wv} : Finset _).card = 3 := by
  rw [card_insert_of_notMem (by simp [ψ₀.symm.injective.eq_iff, Subtype.ext_iff, wa, wd, wv, hg,
                                 hav]),
    card_insert_of_notMem (by simp [ψ₀.symm.injective.eq_iff, Subtype.ext_iff, wd, wv, hdv]),
    card_singleton]
 obtain ⟨φ, hφ, ha, hd, hv⟩ : ∃ φ : Bool × Fin s ≃ _,
    (∀ A, A ∈ Ws.bases ↔ A.map φ.toEmbedding ∈ (M.cdMinor b c).bases) ∧
    φ f0 = wa ∧ φ e0 = wd ∧ φ f1 = wv := by
  cases isWhirl
  · rcases (zo s h6 _).1 ⟨u4, un⟩ with ⟨i, hi⟩ | ⟨hs_eq, hrim⟩
    · exact h9 ψ₀ hψ₀ i hi
    · subst hs_eq; obtain ⟨τ, hτ, _, h0, _, hp, _, hn⟩ := ff 2
      refine h9 (τ.trans ψ₀) (h5 hτ hψ₀) 0 ?_
      have ur : (z9 3 0).map τ.toEmbedding = rimEdges 3 := by
        ext ⟨bl, j⟩; simp only [mem_map, coe_toEmbedding, z9,
          show q7 (0 : Fin 3) = 1 from rfl, mem_insert, mem_singleton,
          exists_eq_or_imp, exists_eq_left,
          show τ (true, 0) = (false, 2) from h0,
          show τ (false, 0) = (false, 0) from hn,
          show τ (true, 1) = (false, 1) from hp,
          rimEdges, mem_filter, mem_univ, true_and]
        rcases j with ⟨k, hk⟩
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> cases bl <;> simp
          [Fin.ext_iff]
      rw [← ur] at hrim; ext z; have hz := Finset.ext_iff.1 hrim (τ z)
      simp only [mem_insert, mem_singleton, mem_map, coe_toEmbedding,
        τ.injective.eq_iff, exists_eq_right, Equiv.symm_trans_apply, Equiv.eq_symm_apply] at hz ⊢
      exact hz
  · obtain ⟨i, hi⟩ := (zf s h6 _).1 ⟨u4, un⟩
    exact h9 ψ₀ hψ₀ i hi
 exact cp isWhirl hr M hs hcs ht hy hbc u0 u8 u1 uh ui ub uj
  φ hφ (congrArg Subtype.val ha) (congrArg Subtype.val hd) (congrArg Subtype.val hv)
private theorem gh {r : ℕ} (hr : 4 ≤ r) {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E)
  (hMr : M.rank = r) (hE : Fintype.card E = 2 * r)
  (hs : M.IsSimple) (hcs : M.IsCosimple) (hpos : 0 < M.bcCount) (hf : M.bcCount < 2 ^ r)
  (q : ∀ t, 2 ≤ t → t ≤ r - 1 → ∀ {F : Type} [DecidableEq F] [Fintype F] (N : FinMatroid F),
   N.rank = t → Fintype.card F = 2 * t → 0 < N.bcCount →
   (N.IsSimple ∨ N.IsCosimple) → 3 * 2 ^ (t - 2) ≤ N.bcCount) :
  ∀ S : Finset E, S.Nonempty → S ≠ univ → S.card < 2 * M.rk S := by
 intro S l h5; have hg := (gl M (by omega)).1 hpos S
 by_contra hh; have h6 : 2 * M.rk S = S.card := by omega
 have h7 : S.card < 2 * r := hE ▸ Finset.card_lt_card (ssubset_univ_iff.2 h5)
 have h3 := card_pos.2 l
 have o : ∀ (N : FinMatroid E) (T : Finset E), N.IsSimple → T.card = 2 → N.rk T ≠ 1 :=
  fun N T hb hT h1 => by
   obtain ⟨C, hCT, hCc⟩ := zg N (by rw [q3, hT]; omega)
   have := (hb C hCc).trans (card_le_card hCT); omega
 have h8 : 2 ≤ M.rk S := by
  by_contra h; exact o M S hs (by omega) (by omega)
 have h0 : 2 ≤ r - M.rk S := by
  by_contra h; have hc : (univ \ S).card = 2 := by
   rw [card_sdiff_of_subset (subset_univ S), card_univ]; omega
  have hd := cc M (univ \ S); rw [Finset.sdiff_sdiff_eq_self (subset_univ S), hc, hMr] at hd
  exact o M.dual _ hcs hc (by omega)
 have c := c7 M l h5 h6.symm; have h9 : (M.restrict S).IsSimple := fun C ⟨hd, hm⟩ => by
  rw [← card_image_of_injective C Subtype.val_injective]
  refine hs _ ⟨(k4 M S C).not.1 hd, fun e he => ?_⟩
  obtain ⟨w, hw, rfl⟩ := mem_image.1 he; have := (k4 M S _).1 (hm w hw)
  rwa [image_erase Subtype.val_injective] at this
 have h1 := q (M.rk S) h8 (by omega) (M.restrict S) (f6 M S)
  (by rw [Fintype.card_coe]; omega) (by by_contra h; simp [eq_zero_of_not_pos h] at c; omega)
  (inl h9)
 have h2 := q (r - M.rk S) h0 (by omega) (M.contract S) (by rw [g6, hMr])
  (by rw [card_subtype_compl, Fintype.card_coe]; omega)
  (by by_contra h; simp [eq_zero_of_not_pos h] at c; omega)
  (inr (cy M S hcs))
 have ha : 9 * 2 ^ (r - 3) ≤ M.bcCount := by
  calc
   9 * 2 ^ (r - 3) = 9 * 2 ^ (1 + (M.rk S - 2) + (r - M.rk S - 2)) := by congr 2; omega
   _ = 2 * (3 * 2 ^ (M.rk S - 2)) * (3 * 2 ^ (r - M.rk S - 2)) := by rw [pow_add, pow_add]; ring
   _ ≤ 2 * (M.restrict S).bcCount * (M.contract S).bcCount :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
   _ = M.bcCount := c.symm
 have : 2 ^ r = 8 * 2 ^ (r - 3) := by
  conv_lhs => rw [show r = r - 3 + 3 by omega]
  rw [pow_add]; ring
 have : 1 ≤ 2 ^ (r - 3) := one_le_two_pow; omega
private theorem fq
   (M : FinMatroid E) {x y z p q : E} (hC : M.IsCircuit {x, p, q}) (hK : M.IsCocircuit {x, y, z})
   (t : p ≠ q) (c : p ≠ x) (o : p ≠ y) (l : q ≠ x) (h0 : q ≠ y) :
   ∃ w, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ M.IsCircuit {x, z, w} := by
 have hz : z = p ∨ z = q := by
   by_contra h3; refine kj M hC hK ?_
   rw [show ({x, p, q} : Finset E) ∩ {x, y, z} = {x} from eq_singleton_iff_unique_mem.2
    ⟨by simp, fun w hw => by
     obtain ⟨h1, h2⟩ := mem_inter.1 hw; simp only [mem_insert, mem_singleton] at h1 h2
     rcases h1 with rfl | rfl | rfl
     · rfl
     · exact (h2.elim c fun h => h.elim o fun h' => h3 (inl h'.symm)).elim
     · exact (h2.elim l fun h => h.elim h0 fun h' => h3 (inr h'.symm)).elim⟩,
    card_singleton]
 rcases hz with rfl | rfl
 · exact ⟨q, l, h0, t.symm, hC⟩
 · exact ⟨p, c, o, t, by convert hC using 1; ext u; simp only [mem_insert, mem_singleton]; tauto⟩
private theorem g8 {r : ℕ} (hr : 4 ≤ r) {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E)
   (hs : M.IsSimple) (hcs : M.IsCosimple) (hE : Fintype.card E = 2 * r)
   (hh : ∀ S : Finset E, S.Nonempty → S ≠ univ → S.card < 2 * M.rk S)
   {a b c d v : E} (l : a ≠ b) (h0 : a ≠ c) (h1 : a ≠ d) (h5 : a ≠ v)
   (o : b ≠ c) (h2 : b ≠ d) (h6 : b ≠ v) (h3 : c ≠ d) (h7 : c ≠ v) (h8 : d ≠ v)
   (h9 : M.IsCircuit {a, b, c}) (hi : M.IsCocircuit {b, c, d})
   (hb : M.IsCircuit {c, d, v}) : (M.cdMinor b c).IsSimple := by
 by_contra hj; obtain ⟨p, q, hpq, hpb, hpc, hqb, hqc, hT'⟩ := kr M hs hcs o hj
 obtain ⟨w, hwb, hwc, hwd, hTw⟩ := fq M hT' hi hpq hpb hpc hqb hqc
 have t : ∀ (S : Finset E) (k : ℕ), a ∈ S → S.card = k → k < 2 * r → 2 * M.rk S ≤ k → False :=
   fun S k ha hc hk hrk => by
     have := hh S ⟨a, ha⟩ fun h => by rw [h, card_univ, hE] at hc; omega
     omega
 by_cases hf : w = a
 · rw [hf] at hTw; refine t {c, b, a, d} 4 (by simp) (by
     rw [card_insert_of_notMem (by simp [o.symm, h0.symm, h3]),
      card_insert_of_notMem (by simp [l.symm, h2]),
      card_insert_of_notMem (by simp [h1]), card_singleton]) (by omega) ?_
   rw [z8 M (by rwa [p3c c b a, p3f b a c]) (by simp) (by simp), z8 M hTw (by simp) (by simp)]
   have := (kz M {a, d}).trans (card_insert_le _ _); simp at this; omega
 · by_cases hg : w = v
   · rw [hg] at hTw; refine t {a, b, c, d, v} 5 (by simp) (by
      rw [card_insert_of_notMem (by simp [l, h0, h1, h5]),
       card_insert_of_notMem (by simp [o, h2, h6]),
       card_insert_of_notMem (by simp [h3, h7]),
       card_insert_of_notMem (by simp [h8]), card_singleton]) (by omega) ?_
     rw [z8 M h9 (by simp) (by simp), z8 M hTw (by simp) (by simp), z8 M hb (by simp) (by simp)]
     have := (kz M {d, v}).trans (card_insert_le _ _); simp at this; omega
   · refine t {w, b, c, a, d, v} 6 (by simp) (by
      rw [card_insert_of_notMem (by simp [hwb, hwc, hf, hwd, hg]),
       card_insert_of_notMem (by simp [o, l.symm, h2, h6]),
       card_insert_of_notMem (by simp [h0.symm, h3, h7]),
       card_insert_of_notMem (by simp [h1, h5]),
       card_insert_of_notMem (by simp [h8]), card_singleton]) (by omega) ?_
     rw [z8 M (p3c d w b ▸ p3c b d w ▸ hTw) (by simp) (by simp),
      z8 M (p3f a b c ▸ h9) (by simp) (by simp),
      z8 M hb (by simp) (by simp)]
     have := (kz M {a, d, v}).trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1))
     simp at this; omega
private theorem kl :
  ∀ (r : ℕ) (hr : 3 ≤ r) {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E),
    M.rank = r → Fintype.card E = 2 * r → 0 < M.bcCount → M.IsSimple → M.IsCosimple →
    2 ^ r - 2 ≤ M.bcCount ∧
    (M.bcCount = 2 ^ r - 2 → IsMatroidIso M (wheelMatroid r hr)) ∧
    (M.bcCount = 2 ^ r - 1 → IsMatroidIso M (whirlMatroid r hr)) := by
 intro r; induction r using Nat.strong_induction_on with
 | h r ih =>
  intro hr E _ _ M hMr hE hpos hs hcs; by_cases uh : r = 3; · subst uh; exact c5 M hMr hE hs hcs
  have h9 : 4 ≤ r := by omega
  have h5 := g4 (s := r - 1) fun t ht _ _ _ _ N hNr hF hNp hNs hNcs =>
    (ih t (by omega) ht N hNr hF hNp hNs hNcs).1
  have w : ∀ {F : Type} [DecidableEq F] [Fintype F] (N : FinMatroid F),
      N.rank = r → Fintype.card F = 2 * r → 0 < N.bcCount → N.bcCount < 2 ^ r →
      N.IsSimple → N.IsCosimple → ¬ N.HasGirthFour →
      2 ^ r - 2 ≤ N.bcCount ∧ (N.bcCount = 2 ^ r - 2 → IsMatroidIso N (wheelMatroid r hr)) ∧
      (N.bcCount = 2 ^ r - 1 → IsMatroidIso N (whirlMatroid r hr)) := by
    intro F _ _ N hNr hF hNp ub hNs hNcs ul; have hnt := gh h9 N hNr hF hNs hNcs hNp ub h5
    have h7 : ∀ S : Finset F, S.Nonempty → S ≠ univ → S.card < 2 * N.dual.rk S := fun S h1 h2 => by
        have := hnt (univ \ S) (nonempty_iff_ne_empty.2 fun h =>
          h2 (Finset.eq_univ_of_forall fun z => of_not_not fun hz =>
           notMem_empty z (h ▸ mem_sdiff.2 ⟨mem_univ z, hz⟩)))
          (fun h => by obtain ⟨z, hz⟩ := h1; exact (mem_sdiff.1 (h ▸ mem_univ z)).2 hz)
        have hd := cc N S; have hc := card_sdiff_of_subset (subset_univ S)
        rw [card_univ, hF] at hc; have := hF ▸ card_le_univ S; omega
    have hp : ∀ x y : F, x ≠ y → 0 < (N.cdMinor x y).bcCount := fun x y =>
      ku N (by omega) (by omega) hNs hNcs hnt
    have ho : ∀ x y : F, x ≠ y → (N.cdMinor x y).rank = r - 1 := fun x y hxy => by
      rw [jf N hxy (q5 N hNs x) (qc N hNcs x y), hNr]
    have uc : ∀ x y : F, x ≠ y → Fintype.card {z : F // z ≠ x ∧ z ≠ y} = 2 * (r - 1) :=
      fun x y hxy => by have := qp hxy; omega
    have h6 : ∀ {x y : F} (hxy : x ≠ y), (N.cdMinor x y).IsSimple ∨ (N.cdMinor x y).IsCosimple →
        3 * 2 ^ (r - 3) ≤ (N.cdMinor x y).bcCount := fun {x y} hxy hor => by
      simpa [show r - 1 - 2 = r - 3 by omega] using
        h5 (r - 1) (by omega) le_rfl _ (ho x y hxy) (uc x y hxy) (hp x y hxy) hor
    have ui : 2 ^ r = 8 * 2 ^ (r - 3) := by rw [show r = r - 3 + 3 by omega, pow_add, mul_comm]; rfl
    have um : 1 ≤ 2 ^ (r - 3) := one_le_two_pow
    obtain ⟨C0, hC0, hC03⟩ : ∃ C, N.IsCircuit C ∧ C.card = 3 := of_not_not fun uk =>
      ul fun C hC => by have := hNs C hC; by_cases h : C.card = 3; exacts [(uk ⟨C, hC, h⟩).elim, by
                         omega]
    obtain ⟨a0, b0, c0, o, l, h0, rfl⟩ := card_eq_three.1 hC03
    obtain ⟨a, b1, c1, hab1, hac1, hb1c1, hT1', hncs1⟩ : ∃ a b1 c1 : F, a ≠ b1 ∧ a ≠ c1 ∧ b1 ≠ c1 ∧
          N.IsCircuit {a, b1, c1} ∧ ¬ (N.cdMinor a b1).IsCosimple := by
      by_cases h1 : (N.cdMinor a0 b0).IsCosimple
      · by_cases h2 : (N.cdMinor b0 c0).IsCosimple
        · refine ⟨c0, a0, b0, l.symm, h0.symm, o, (p3c b0 c0 a0 ▸ p3c a0 b0 c0 ▸ hC0), fun h3 => ?_⟩
          have := gw N (by omega) hNs hNcs o h0 l.symm hC0
          have := h6 o (inr h1); have := h6 h0 (inr h2); have := h6 l.symm (inr h3); omega
        · exact ⟨b0, c0, a0, h0, o.symm, l.symm, p3c a0 b0 c0 ▸ hC0, h2⟩
      · exact ⟨a0, b0, c0, o, l, h0, hC0, h1⟩
    obtain ⟨p, q, hpq, hpa, hf, hqa, hh, hK1'⟩ := jn N hNs hNcs hab1 hncs1
    obtain ⟨d, hj, hda, hm, hn⟩ := fq N.dual hK1' (show N.dual.dual.IsCircuit {b1, a, c1} by
        rw [g2]; convert hT1' using 1; ext z; simp only [mem_insert, mem_singleton]; tauto)
      hpq hf hpa hh hqa
    obtain ⟨b, c, hab, hac, hbc, hbd, hcd, hT1, hK1, hle_cb⟩ :
        ∃ b c : F, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ N.IsCircuit {a, b, c} ∧
          N.IsCocircuit {b, c, d} ∧ (N.cdMinor c b).bcCount ≤ (N.cdMinor b c).bcCount :=
      if ua : (N.cdMinor c1 b1).bcCount ≤ (N.cdMinor b1 c1).bcCount then
        ⟨b1, c1, hab1, hac1, hb1c1, hj.symm, hm.symm, hT1', hn, ua⟩
      else ⟨c1, b1, hac1, hab1, hb1c1.symm, hm.symm, hj.symm, (p3s a b1 c1 ▸ hT1'),
        (p3f b1 c1 d ▸ hn), by omega⟩
    have un : N.bcCount = (N.cdMinor a b).bcCount + (N.cdMinor b c).bcCount +
        (N.cdMinor c b).bcCount := by
      rw [gw N (by omega) hNs hNcs hab hbc hac.symm hT1, gu N (by omega) hNs hNcs hac.symm hab hbc
          (p3c b c a ▸ p3c a b c ▸ hT1)]
    have ha : ∀ {x y : F} (hxy : x ≠ y), 2 ^ (r - 2) ≤ (N.cdMinor x y).bcCount :=
      fun {x y} hxy => by
        simpa [ho x y hxy, show r - 1 - 1 = r - 2 by omega] using
          bcCount_ge_two_pow (N.cdMinor x y) (by rw [ho x y hxy]; omega) (hp x y hxy)
    clear hK1' hpq hpa hf hqa hh p q a0 b0 c0 o l h0 hC0 hC03
    have hq := ha hab; have hu := ha hbc.symm
    have uj : 2 ^ (r - 2) = 2 * 2 ^ (r - 3) := by rw [show r - 2 = r - 3 + 1 by omega, pow_succ]
                                                  ring
    obtain ⟨p1, q1, u0, u1, u2, u3, u4, hT'⟩ := kr N hNs hNcs
      hbc.symm fun h => by have := h6 hbc.symm (inl h); omega
    obtain ⟨v, hvc, hvb, hvd, hT2⟩ := fq N hT' (p3f b c d ▸ hK1) u0 u1 u2 u3 u4
    have ud : a ≠ v := fun h => by
      subst h; have hc4 : ({b, c, a, d} : Finset F).card = 4 := by
        rw [card_insert_of_notMem (by simp [hbc, hab.symm, hbd]),
          card_insert_of_notMem (by simp [hac.symm, hcd]),
          card_insert_of_notMem (by simp [hda.symm]), card_singleton]
      have ht := hnt {b, c, a, d} ⟨a, by simp⟩ fun h => by rw [h, card_univ, hF] at hc4; omega
      rw [z8 N (p3f a b c ▸ hT1) (by simp) (by simp), z8 N hT2 (by simp) (by simp), hc4] at ht
      have := (kz N {a, d}).trans (card_insert_le _ _); simp at this; omega
    obtain ⟨p2, q2, u5, u6, u7, u8, u9, hK'⟩ := jn N hNs hNcs
      hbc.symm fun h => by have := h6 hbc.symm (inr h); omega
    obtain ⟨u, hub, huc, hua, hK0'⟩ := fq N.dual hK'
      (show N.dual.dual.IsCircuit {b, c, a} from (g2 N).symm ▸ p3c a b c ▸ hT1)
      u5 u7 u6 u9 u8
    have hK0 : N.IsCocircuit {u, a, b} := (p3s b a u).trans (p3c b u a) ▸ hK0'
    have ue : d ≠ u := fun h => by
      subst h; have hc4 : ({c, b, a, d} : Finset F).card = 4 := by
        rw [card_insert_of_notMem (by simp [hbc.symm, hac.symm, hcd]),
          card_insert_of_notMem (by simp [hab.symm, hbd]),
          card_insert_of_notMem (by simp [hda.symm]), card_singleton]
      have ht := h7 {c, b, a, d} ⟨a, by simp⟩ fun h => by rw [h, card_univ, hF] at hc4; omega
      rw [z8 N.dual (p3f b c d ▸ hK1) (by simp) (by simp), z8 N.dual hK0' (by simp) (by simp),
        hc4] at ht
      have := (kz N.dual {a, d}).trans (card_insert_le _ _); simp at this; omega
    have hb := g8 h9 N hNs hNcs hF hnt hab hac hda.symm ud
      hbc hbd hvb.symm hcd hvc.symm hvd.symm hT1 hK1 hT2
    have h8 : (N.cdMinor b c).IsCosimple := jc ⟨subtypeEquivRight fun _ => and_comm, kf N hbc
        (q5 N hNs b) (qc N hNcs b c)
        (q5 N.dual hNcs c) (qc N.dual (zj N hNs) c b)⟩
      (g8 h9 N.dual hNcs (zj N hNs) hF h7
        hcd.symm hbd.symm hda ue hbc.symm hac.symm huc.symm hab.symm hub.symm hua.symm
        (p3f c d b ▸ p3c b c d ▸ hK1)
        (show N.dual.dual.IsCircuit {c, b, a} from
          (g2 N).symm ▸ p3s c a b ▸ p3c b c a ▸ p3c a b c ▸ hT1)
        (p3s b u a ▸ hK0'))
    have hv := ih (r - 1) (by omega) (by omega) (N.cdMinor b c)
      (ho b c hbc) (uc b c hbc) (hp b c hbc) hb h8
    have : 2 ^ (r - 1) = 4 * 2 ^ (r - 3) := by rw [show r - 1 = r - 3 + 2 by omega, pow_add]; ring
    have hrec : ∀ bw : Bool, IsMatroidIso (N.cdMinor b c)
        (if bw then whirlMatroid (r - 1) (by omega) else wheelMatroid (r - 1) (by omega)) →
        (N.cdMinor a b).bcCount ≤ 2 ^ (r - 2) + 1 →
        IsMatroidIso N (if bw then whirlMatroid r hr else wheelMatroid r hr) :=
      fun bw hi ua => gy bw h9 N hNr hF hNs hNcs
        hab hac hda.symm ud hua.symm hbc hbd hvb.symm hub.symm hcd hvc.symm huc.symm hvd.symm
        ue hT1 hK1 hT2 hK0 ua hi
    refine ⟨by omega, fun _ => hrec false (hv.2.1 (by omega)) (by omega), fun _ => ?_⟩
    by_cases he : (N.cdMinor b c).bcCount = 2 ^ (r - 1) - 2
    · have := (qi (hrec false (hv.2.1 he) (by omega))).trans (wheel_bcCount r hr); omega
    · exact hrec true (hv.2.2 (by omega)) (by omega)
  by_cases uf : 2 ^ r ≤ M.bcCount; · exact ⟨by omega, fun _ => by omega, fun _ => by omega⟩
  have hw := Nat.lt_of_not_ge uf; by_cases hg : M.HasGirthFour
  · by_cases hy : M.HasCogirthFour
    · have hnt := gh h9 M hMr hE hs hcs hpos hw h5
      exact (uf (f9 M h9 hMr hE hg hy fun x y hxy => by
        have hrec := ih (r - 1) (by omega) (by omega) (M.cdMinor x y)
          (by rw [jf M hxy (q5 M hs x) (qc M hcs x y), hMr])
          (by have := qp hxy; omega)
          (ku M (by omega) (by omega) hs hcs hnt hxy)
          (f7 M hg hcs hxy)
          (j8 M hs hy hxy)
        exact ⟨hrec.1, fun hl => if he : (M.cdMinor x y).bcCount = 2 ^ (r - 1) - 2 then
          inl (hrec.2.1 he) else inr (hrec.2.2 (by omega))⟩)).elim
    · have hd := w M.dual (by rw [gx, hE, hMr]; omega) hE
        ((ki M).symm ▸ hpos) ((ki M).symm ▸ hw) hcs
        (zj M hs) hy
      rw [ki] at hd; have ug : ∀ {W : FinMatroid (Bool × Fin r)}, IsMatroidIso M.dual W →
          IsMatroidIso W.dual W → IsMatroidIso M W := fun h1 h2 => by
        obtain ⟨φ, hφ⟩ := pa6 (cb h1) h2; exact ⟨φ, fun B => by simpa [g2] using hφ B⟩
      exact ⟨hd.1, fun h => ug (hd.2.1 h) (cm r hr), fun h => ug (hd.2.2 h) (fh r hr)⟩
  · exact w M hMr hE hpos hw hs hcs hg
end

/-- Sub-`2^r` rigidity of simple and cosimple block matroids: every simple and cosimple matroid
`M` of rank `r ≥ 3` on `2r` elements with `0 < Δ(M)` satisfies `2^r - 2 ≤ Δ(M)`, with equality
`Δ(M) = 2^r - 2` if and only if `M ≅ M(W_r)` and `Δ(M) = 2^r - 1` if and only if `M ≅ 𝒲_r`. -/
theorem simple_cosimple_sub_two_pow_rigidity {r : ℕ} (hr : 3 ≤ r)
    {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E)
    (hMr : M.rank = r) (hE : Fintype.card E = 2 * r) (hpos : 0 < M.bcCount)
    (hs : M.IsSimple) (hcs : M.IsCosimple) :
    2 ^ r - 2 ≤ M.bcCount ∧
    (M.bcCount = 2 ^ r - 2 ↔ IsMatroidIso M (wheelMatroid r hr)) ∧
    (M.bcCount = 2 ^ r - 1 ↔ IsMatroidIso M (whirlMatroid r hr)) := by
 obtain ⟨hlb, hw, hwh⟩ := kl r hr M hMr hE hpos hs hcs
 exact ⟨hlb, ⟨hw, fun hi => (qi hi).trans (wheel_bcCount r hr)⟩,
  ⟨hwh, fun hi => (qi hi).trans (whirl_bcCount r hr)⟩⟩

/-- Sharp `3 * 2^(r - 2)` base-cobase lower bound for every simple or cosimple block matroid
of rank `r ≥ 2` with `0 < Δ(M)`. -/
theorem simple_or_cosimple_bcCount_ge {r : ℕ} (hr : 2 ≤ r)
    {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E)
    (hMr : M.rank = r) (hE : Fintype.card E = 2 * r) (hpos : 0 < M.bcCount)
    (hor : M.IsSimple ∨ M.IsCosimple) :
    3 * 2 ^ (r - 2) ≤ M.bcCount :=
 g4 (fun t ht _ _ _ _ N q hF c o w => (kl t ht N q hF c o w).1) r hr le_rfl M hMr hE hpos hor

/-- Unconditional confirmation of Conjecture 6.6 of Ramirez Alfonsin and Stamate
(`arXiv:2611.39094`): a matroid `M` of rank `r ≥ 3` on `2r` elements admits a complementary
basis pair with `Δ^M_{B₁, B₂} = 2^r - 1` (equivalently `Δ(M) = 2^r - 1`) if and only if `M`
is isomorphic to the rank-`r` whirl `𝒲_r`. -/
theorem whirl_uniqueness_conjecture {r : ℕ} (hr : 3 ≤ r)
    {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E)
    (hMr : M.rank = r) (hE : Fintype.card E = 2 * r) :
    (∃ B₁ ∈ M.bases, ∃ B₂ ∈ M.bases,
      (B₁ \ B₂).card = r ∧ deltaPair M B₁ B₂ = 2 ^ r - 1) ↔
    IsMatroidIso M (whirlMatroid r hr) := by
 have t : 0 < 2 ^ r - 1 ∧ (2 ^ r - 1) % 2 = 1 := by
   have : 2 ^ r = 2 * 2 ^ (r - 1) := by conv_lhs => rw [show r = r - 1 + 1 by omega, pow_succ']
   have : 1 ≤ 2 ^ (r - 1) := one_le_two_pow; omega
 have w : ∀ (N : FinMatroid E), N.rank = r → N.bcCount = 2 ^ r - 1 → N.IsSimple :=
   fun N hNr hNb C hC => by
    by_contra c; have h0 := card_pos.2 (ky N hC); have h1 : C.card ≠ 1 := fun h => by
     obtain ⟨e, rfl⟩ := card_eq_one.1 h; exact hC.1 (j2 N (by omega) e)
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (by omega : C.card = 2)
    have := kx N (by omega) hxy hC; omega
 refine ⟨?_, fun ⟨φ, hφ⟩ => ?_⟩
 · rintro ⟨B₁, hB1, B₂, hB2, hd, hdel⟩
   rw [k8 M hB1 hB2 (by omega) (by omega) (by omega)] at hdel
   exact (kl r hr M hMr hE (by omega) (w M hMr hdel)
    (w M.dual (by rw [gx, hE, hMr]; omega) ((ki M).trans hdel))).2.2 hdel
 · let B₁ := (rimEdges r).map φ.symm.toEmbedding
   let B₂ := (spokeEdges r).map φ.symm.toEmbedding
   have h1 : B₁ ∈ M.bases := (hφ B₁).mpr (by
    convert (q8 r hr _).2 (inl rfl) using 1; ext z; simp [B₁])
   have h2 : B₂ ∈ M.bases := (hφ B₂).mpr (by
    convert (q8 r hr _).2 (inr (kb r hr)) using 1
    ext z; simp [B₂])
   have q : Disjoint B₁ B₂ := disjoint_left.2 fun _ m1 m2 => by
    obtain ⟨u, u1, rfl⟩ := mem_map.1 m1; obtain ⟨v, v2, he⟩ := mem_map.1 m2
    cases φ.symm.injective he
    exact Bool.noConfusion ((mem_filter.1 u1).2.symm.trans (mem_filter.1 v2).2)
   exact ⟨B₁, h1, B₂, h2, by rw [q.sdiff_eq_left, card_map, qz], by
    have o : Fintype.card E = 2 * r := (Fintype.card_congr φ).trans (qe r)
    have hMr' : M.rank = r := by rw [← q4 M h1, card_map, qz]
    have l : (B₁ \ B₂).card = r := by rw [q.sdiff_eq_left, card_map, qz]
    rw [k8 M h1 h2 (by omega) (by omega) (by omega), qi ⟨φ, hφ⟩, whirl_bcCount r hr]⟩

/-! ### Section 7: Exact Sub-`2^r` Dyadic Spectrum, `2^r - 2` Classification, and Minor Detection -/

private theorem fu {E : Type*} [DecidableEq E] [Fintype E]
   (M : FinMatroid E) (hr : 2 ≤ M.rank) (hpos : 0 < M.bcCount)
   (hn : ¬ (M.IsSimple ∧ M.IsCosimple)) :
   ∃ x y : E, ∃ _ : x ≠ y, (M.IsCircuit {x, y} ∨ M.IsCocircuit {x, y}) ∧
    M.bcCount = 2 * (M.cdMinor x y).bcCount := by
 have w : ∀ (N : FinMatroid E), 0 < N.bcCount → ¬ N.IsSimple →
    ∃ x y, x ≠ y ∧ N.IsCircuit {x, y} := fun N hp q => by
   obtain ⟨C, hC, hlt⟩ : ∃ C, N.IsCircuit C ∧ C.card < 3 := of_not_not
    fun h => q fun C hC => Nat.le_of_not_lt fun hl => h ⟨C, hC, hl⟩
   have := card_pos.2 (ky N hC); have : C.card ≠ 1 := fun h => by
    obtain ⟨e, rfl⟩ := card_eq_one.1 h; exact hC.1 (j2 N hp e)
   obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 (by omega : C.card = 2)
   exact ⟨x, y, hxy, hC⟩
 by_cases hs : M.IsSimple
 · obtain ⟨x, y, hxy, hK⟩ := w M.dual ((ki M).symm ▸ hpos) fun h => hn ⟨hs, h⟩
   exact ⟨x, y, hxy, inr hK, gj M (qj M hpos) hr hxy hK⟩
 · obtain ⟨x, y, hxy, hC⟩ := w M hpos hs
   exact ⟨x, y, hxy, inl hC, kx M hr hxy hC⟩
private def pag {E : Type*} [DecidableEq E] [Fintype E]
  (M : FinMatroid E) : FinMatroid (E ⊕ Bool) where
 bases := (M.bases ×ˢ univ).image fun p => insert (Sum.inr p.2) (p.1.map Embedding.inl)
 nonempty := by
  obtain ⟨B, hB⟩ := M.nonempty; exact ⟨_, mem_image.2 ⟨(B, false), by simp [hB], rfl⟩⟩
 exchange := fun _ _ h1 h2 x hx => by
  obtain ⟨⟨A1, b1⟩, m1, rfl⟩ := mem_image.1 h1; obtain ⟨⟨A2, b2⟩, m2, rfl⟩ := mem_image.1 h2
  obtain ⟨x1, x2⟩ := mem_sdiff.1 hx; rcases mem_insert.1 x1 with rfl | hxA
  · refine ⟨Sum.inr b2, mem_sdiff.2 ⟨mem_insert_self _ _,
     by simp [show b2 ≠ b1 from fun h => x2 (h ▸ mem_insert_self _ _)]⟩, ?_⟩
    rw [erase_insert (by simp)]
    exact mem_image.2 ⟨(A1, b2), by simp [(mem_product.1 m1).1], rfl⟩
  · obtain ⟨e, he, rfl⟩ := mem_map.1 hxA
    obtain ⟨f, hf, hA'⟩ := M.exchange (mem_product.1 m1).1 (mem_product.1 m2).1
     (mem_sdiff.2 ⟨he, fun h => x2 (mem_insert_of_mem (mem_map_of_mem _ h))⟩)
    exact ⟨Sum.inl f, mem_sdiff.2 ⟨mem_insert_of_mem
      (mem_map_of_mem _ (mem_sdiff.1 hf).1), by simp [(mem_sdiff.1 hf).2]⟩,
     mem_image.2 ⟨(insert f (A1.erase e), b1), mem_product.2 ⟨hA', mem_univ _⟩,
      Finset.ext fun | Sum.inl z => by by_cases h : z = f <;> simp [h] | Sum.inr _ => by simp⟩⟩
private theorem pap {E : Type*} [DecidableEq E] [Fintype E] (M : FinMatroid E)
  (hpos : 0 < Fintype.card E) :
  (pag M).rank = M.rank + 1 ∧ Fintype.card (E ⊕ Bool) = Fintype.card E + 2 ∧
  (pag M).bcCount = 2 * M.bcCount := by
 obtain ⟨B0, hB0⟩ := M.nonempty
 refine ⟨(q4 (pag M) (mem_image.2 ⟨(B0, false), by simp [hB0], rfl⟩)).symm.trans
  (by simp [q4 M hB0]), by simp, ?_⟩
 have w : (pag M).baseCobase.card = 2 * M.baseCobase.card := by
  rw [mul_comm, ← card_bool, ← card_univ, ← card_product]
  refine (card_bij (fun (p : Finset E × Bool) _ => insert (Sum.inr p.2) (p.1.map Embedding.inl))
   (fun ⟨A, b⟩ h => by
    obtain ⟨a1, a2⟩ := mem_filter.1 (mem_product.1 h).1
    have hc : (univ : Finset (E ⊕ Bool)) \ insert (Sum.inr b) (A.map Embedding.inl) =
      insert (Sum.inr (!b)) ((univ \ A).map Embedding.inl) := by
     ext (_ | c); · simp
     cases b <;> cases c <;> simp
    exact mem_filter.2 ⟨mem_image.2 ⟨(A, b), by simp [a1], rfl⟩,
     hc ▸ mem_image.2 ⟨(univ \ A, !b), by simp [a2], rfl⟩⟩)
   (fun ⟨A1, b1⟩ _ ⟨A2, b2⟩ _ he => Prod.ext
    (Finset.ext fun e => by simpa using Finset.ext_iff.1 he (Sum.inl e))
    (by have := Finset.ext_iff.1 he (Sum.inr b1); simpa [eq_comm] using this))
   fun X hX => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hX; obtain ⟨⟨A1, b1⟩, m1, rfl⟩ := mem_image.1 h1
    obtain ⟨⟨A2, b2⟩, m2, he⟩ := mem_image.1 h2; have hA : univ \ A1 = A2 := Finset.ext fun e => by
     simpa using (Finset.ext_iff.1 he (Sum.inl e)).symm
    exact ⟨(A1, b1), mem_product.2 ⟨mem_filter.2
     ⟨(mem_product.1 m1).1, hA.symm ▸ (mem_product.1 m2).1⟩,
     mem_univ _⟩, rfl⟩).symm
 have := qn (pag M) (by simp); have := qn M hpos; omega
private theorem pam :
  (uniformMatroid 2 4 (by omega)).rank = 2 ∧ (uniformMatroid 2 4 (by omega)).bcCount = 3 := by
 let U := uniformMatroid 2 4 (by omega)
 have w : ({0, 1} : Finset (Fin 4)) ∈ U.bases := by simp [U, uniformMatroid]
 have hr : U.rank = 2 := (q4 U w).symm.trans rfl
 refine ⟨hr, (ke U hr (by simp) (inl fun C hC => ?_)).1⟩
 by_contra h; obtain ⟨D, hDs, hDc⟩ := exists_subset_card_eq (s := univ \ C) (n := 2 - C.card)
  (by rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin]; omega)
 exact hC.1 ⟨C ∪ D, mem_powersetCard.2 ⟨subset_univ _, by
  rw [card_union_of_disjoint (disjoint_left.2 fun _ a b =>
   (mem_sdiff.1 (hDs b)).2 a), hDc]; omega⟩, subset_union_left⟩

/-- Dyadic sub-`2^r` quantization of base-cobase counts: every finite matroid `M` of rank `r ≥ 1`
with `0 < Δ(M) < 2^r` satisfies `Δ(M) = 2^r - 2^k` for some integer `0 ≤ k < r`. -/
theorem dyadic_sub_two_pow_quantization :
    ∀ (r : ℕ), 1 ≤ r → ∀ {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E),
      M.rank = r → 0 < M.bcCount → M.bcCount < 2 ^ r →
      ∃ k : ℕ, k < r ∧ M.bcCount = 2 ^ r - 2 ^ k := by
 intro r hr; induction r with
 | zero => omega
 | succ m ih =>
  intro E _ _ M hMr hpos q; have hE := hMr ▸ qj M hpos
  by_cases t : m = 0; · subst t; exact ⟨0, by omega, j4 M hMr hE hpos⟩
  by_cases c : m = 1
  · subst c
    by_cases hor : M.IsSimple ∨ M.IsCosimple
    · exact ⟨0, by omega, (ke M hMr hE hor).1⟩
    · obtain ⟨_, _, _, _, h2⟩ := fu M (by omega) hpos fun h => hor (inl h.1)
      exact ⟨1, by omega, by norm_num at q ⊢; omega⟩
  · by_cases w : M.IsSimple ∧ M.IsCosimple
    · have := (kl (m + 1) (by omega) M hMr hE hpos w.1 w.2).1
      exact if he : M.bcCount = 2 ^ (m + 1) - 2 then ⟨1, by omega, he⟩
       else ⟨0, by omega, by rw [pow_zero]; omega⟩
    · obtain ⟨x, y, hxy, _, h2⟩ := fu M (by omega) hpos w
      have h1 := qj (M.cdMinor x y) (by omega)
      rw [qp hxy] at h1; obtain ⟨j, hj, hmj⟩ := ih (by omega) (M.cdMinor x y) (by omega) (by omega)
       (by rw [pow_succ'] at q; omega)
      exact ⟨j + 1, by omega, by rw [h2, hmj, pow_succ', pow_succ', Nat.mul_sub_left_distrib]⟩

/-- Attainment of the entire sub-`2^r` dyadic spectrum: for every `r ≥ 1` and `0 ≤ k < r`, there
exists a finite matroid `M` of rank `r` on `2r` elements with `Δ(M) = 2^r - 2^k`. -/
theorem dyadic_sub_two_pow_attained (r k : ℕ) (hk : k < r) :
    ∃ (E : Type) (_ : DecidableEq E) (_ : Fintype E) (M : FinMatroid E),
      M.rank = r ∧ Fintype.card E = 2 * r ∧ M.bcCount = 2 ^ r - 2 ^ k := by
 have w : ∀ s, 1 ≤ s → ∃ (E : Type) (_ : DecidableEq E) (_ : Fintype E) (M : FinMatroid E),
    M.rank = s ∧ Fintype.card E = 2 * s ∧ M.bcCount = 2 ^ s - 1 := fun s hs => by
  by_cases h1 : s = 1
  · subst h1; let U := uniformMatroid 1 2 (by omega)
    have h0 : ({0} : Finset (Fin 2)) ∈ U.bases := by simp [U, uniformMatroid]
    have hr : U.rank = 1 := (q4 U h0).symm.trans rfl
    exact ⟨Fin 2, inferInstance, inferInstance, U, hr, rfl, j4 U hr rfl
     ((zh U).2 ⟨{0}, mem_filter.2 ⟨h0, by
      rw [show univ \ ({0} : Finset (Fin 2)) = {1} by
       ext ⟨i, _⟩; match i with | 0 => simp | 1 => simp]; simp [U, uniformMatroid]⟩⟩)⟩
  by_cases h2 : s = 2
  · subst h2; exact ⟨Fin 4, inferInstance, inferInstance, _, pam.1, rfl, pam.2⟩
  exact ⟨_, inferInstance, inferInstance, whirlMatroid s (by omega),
    qy s (by omega), qe s, whirl_bcCount s (by omega)⟩
 suffices ∀ t s, 1 ≤ s → ∃ (E : Type) (_ : DecidableEq E) (_ : Fintype E) (M : FinMatroid E),
    M.rank = s + t ∧ Fintype.card E = 2 * (s + t) ∧ M.bcCount = 2 ^ (s + t) - 2 ^ t by
  simpa [sub_add_cancel hk.le] using this k (r - k) (by omega)
 intro t; induction t with
 | zero => exact fun s hs => by simpa using w s hs
 | succ t ih =>
  intro s hs; obtain ⟨E, de, ft, M, hMr, hE, hbc⟩ := ih s hs; have q := @pap E de ft M (by omega)
  exact ⟨E ⊕ Bool, @instDecidableEqSum _ _ de inferInstance, @instFintypeSum _ _ ft inferInstance,
    @pag E de ft M, by omega, by omega, by
     rw [q.2.2, hbc, Nat.mul_sub_left_distrib, ← pow_succ', ← pow_succ', Nat.add_assoc]⟩

/-- Complete classification of `Δ(M) = 2^r - 2` for all `r ≥ 3`: a rank-`r` matroid `M` on `2r`
elements satisfies `Δ(M) = 2^r - 2` if and only if either `M ≅ M(W_r)` or `M` is a parallel or
series extension of `U_{2, 4}` (for `r = 3`) or of `𝒲_{r - 1}` (for `r ≥ 4`). -/
theorem bcCount_eq_two_pow_sub_two_iff {r : ℕ} (hr : 3 ≤ r)
    {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E)
    (hMr : M.rank = r) (hE : Fintype.card E = 2 * r) :
    M.bcCount = 2 ^ r - 2 ↔
      IsMatroidIso M (wheelMatroid r hr) ∨
      ∃ x y : E, ∃ _ : x ≠ y, (M.IsCircuit {x, y} ∨ M.IsCocircuit {x, y}) ∧
        (if h4 : 4 ≤ r then IsMatroidIso (M.cdMinor x y)
           (whirlMatroid (r - 1) (Nat.le_sub_one_of_lt h4))
         else IsMatroidIso (M.cdMinor x y) (uniformMatroid 2 4 (Nat.le_add_left 2 2))) := by
 have h8 : 8 ≤ 2 ^ r := le_trans (by norm_num : 8 ≤ 2 ^ 3) (pow_le_pow_right (by omega) hr)
 have l : 2 ^ r - 2 = 2 * (2 ^ (r - 1) - 1) := by
   rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', show r - 1 + 1 = r by omega]
 refine ⟨fun h3 => ?_, ?_⟩
 · by_cases t : M.IsSimple ∧ M.IsCosimple
   · exact inl ((kl r hr M hMr hE (by omega) t.1 t.2).2.1 h3)
   obtain ⟨x, y, hxy, w, h2⟩ := fu M (by omega) (by omega) t
   have o : (M.cdMinor x y).bcCount = 2 ^ (r - 1) - 1 := by omega
   have c : Fintype.card {z : E // z ≠ x ∧ z ≠ y} = 2 * (r - 1) := by
     have := qp hxy; omega
   have q : (M.cdMinor x y).rank = r - 1 := by
     have := qj (M.cdMinor x y) (by omega); omega
   refine inr ⟨x, y, hxy, w, ?_⟩; split_ifs with h4
   · obtain ⟨B, hB⟩ := (zh (M.cdMinor x y)).1 (by omega)
     obtain ⟨b1, b2⟩ := mem_filter.1 hB; have h0 : B \ (univ \ B) = B := Finset.ext fun z => by simp
     have h1 : (B \ (univ \ B)).card = r - 1 := by rw [h0, q4 _ b1, q]
     exact (whirl_uniqueness_conjecture _ (M.cdMinor x y) q c).1 ⟨B, b1, univ \ B, b2,
       h1, (k8 _ b1 b2 (by omega) (by omega) (by omega)).trans o⟩
   · have hr3 : r = 3 := by omega
     subst hr3; norm_num at o q c; exact (ke _ q c (of_not_not fun hn => by
       obtain ⟨_, _, _, _, h2'⟩ := fu _ (by omega) (by omega) fun h => hn (inl h.1)
       omega)).2
 · rintro (hi | ⟨x, y, hxy, w, hm⟩)
   · exact (qi hi).trans (wheel_bcCount r hr)
   · rw [w.elim (kx M (by omega) hxy) (gj M (by omega) (by omega) hxy), l]
     refine congrArg (2 * ·) ?_; split_ifs at hm with h4
     · exact (qi hm).trans (whirl_bcCount (r - 1) _)
     · have hr3 : r = 3 := by omega
       subst hr3; exact (qi hm).trans pam.2

/-- Necessary and sufficient `Δ`-invariant detection criterion for `𝒲_r`-minors (`r ≥ 3`): an
arbitrary finite matroid `M` has a minor isomorphic to the whirl `𝒲_r` if and only if `M` admits
equicardinal independent sets `I₁, I₂` with `rk_M(I₁ ∪ I₂) = |I₁|`, `|I₁ \ I₂| = r`, and
`Δ^M_{I₁, I₂} = 2^r - 1`. -/
theorem has_whirl_minor_iff {r : ℕ} (hr : 3 ≤ r)
    {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E) :
    M.HasMinor (whirlMatroid r hr) ↔
      ∃ I₁ I₂ : Finset E, M.IsIndep I₁ ∧ M.IsIndep I₂ ∧ I₁.card = I₂.card ∧
        (I₁ \ I₂).card = r ∧ M.rk (I₁ ∪ I₂) = I₁.card ∧ deltaPair M I₁ I₂ = 2 ^ r - 1 := by
 have hv : 0 < 2 ^ r - 1 := by
   have : 8 ≤ 2 ^ r := le_trans (by norm_num : 8 ≤ 2 ^ 3) (pow_le_pow_right (by omega) hr); omega
 refine ⟨fun ⟨U, C, c⟩ => ?_, fun ⟨I₁, I₂, hl, hu, hc, h6, hm, hh⟩ => ?_⟩
 · let N := (M.restrict U).contract C
   obtain ⟨J, _, hJC, hJi, hJc⟩ := qd (M.restrict U) (zz _) (empty_subset C)
   have hNr : N.rank = r := by
    obtain ⟨B, hB⟩ := N.nonempty; rw [← q4 N hB, ← card_map c.choose.toEmbedding,
      q4 _ ((c.choose_spec B).1 hB), qy]
   obtain ⟨A, hA⟩ := (zh N).1 (by rwa [qi c, whirl_bcCount r hr])
   obtain ⟨a1, a2⟩ := mem_filter.1 hA; have h3 := (qk M U _).1 ((z7 _ hJC hJi hJc A).1 a1)
   have ha := (qk M U _).1 ((z7 _ hJC hJi hJc (univ \ A)).1 a2)
   let o : Finset {x : U // x ∉ C} → Finset E := fun S => S.image (·.1.1)
   let X1 := o A; let X2 := o (univ \ A); let K := J.image Subtype.val
   rw [image_union, image_image] at h3 ha
   have h5 : ∀ {S : Finset {x : U // x ∉ C}}, Disjoint (o S) K := fun {S} => disjoint_left.2
    fun _ h1 h2 => by
              obtain ⟨v, _, rfl⟩ := mem_image.1 h1
              obtain ⟨w, hw, he⟩ := mem_image.1 h2; exact v.2 (Subtype.ext he ▸ hJC hw)
   have hi : Disjoint X1 X2 := disjoint_left.2 fun _ h1 h2 => by
    obtain ⟨v1, m1, rfl⟩ := mem_image.1 h1; obtain ⟨v2, m2, he⟩ := mem_image.1 h2
    exact (mem_sdiff.1 m2).2 (Subtype.ext (Subtype.ext he) ▸ m1)
   have hf : X1.card = r := (card_image_of_injective A
    fun _ _ h => Subtype.ext (Subtype.ext h)).trans ((q4 N a1).trans hNr)
   have h6 : ((X1 ∪ K) \ (X2 ∪ K)).card = r := by
    rw [show (X1 ∪ K) \ (X2 ∪ K) = X1 from Finset.ext fun e =>
      ⟨fun h => (mem_union.1 (mem_sdiff.1 h).1).resolve_right
        fun k => (mem_sdiff.1 h).2 (mem_union_right _ k),
       fun x => mem_sdiff.2 ⟨mem_union_left _ x, fun h =>
         (mem_union.1 h).elim (disjoint_left.1 hi x) (disjoint_left.1 h5 x)⟩⟩, hf]
   let V := (X1 ∪ K) ∪ (X2 ∪ K)
   have hb : V ⊆ U := fun _ he => by
    rcases mem_union.1 he with h | h <;> rcases mem_union.1 h with h' | h'
    · obtain ⟨v, _, rfl⟩ := mem_image.1 h'; exact v.1.2
    · obtain ⟨w, _, rfl⟩ := mem_image.1 h'; exact w.2
    · obtain ⟨v, _, rfl⟩ := mem_image.1 h'; exact v.1.2
    · obtain ⟨w, _, rfl⟩ := mem_image.1 h'; exact w.2
   have l : (X1 ∪ K).card = M.rk U := by
    have h := card_image_of_injective (A.image Subtype.val ∪ J) Subtype.val_injective
    rw [image_union, image_image] at h; exact h.trans h3.2
   have h7 : (X1 ∪ K).card = (X2 ∪ K).card := l.trans (by
    have h := card_image_of_injective ((univ \ A).image Subtype.val ∪ J) Subtype.val_injective
    rw [image_union, image_image] at h; exact (h.trans ha.2).symm)
   have h0 : M.rk V = (X1 ∪ K).card := le_antisymm (l.symm ▸ zw M hb)
    ((q3 M _).1 h3.1 ▸ zw M subset_union_left)
   refine ⟨X1 ∪ K, X2 ∪ K, h3.1, ha.1, h7, h6, h0, ?_⟩
   rw [z5 M (I₁ := X1 ∪ K) (I₂ := X2 ∪ K) h3.1 ha.1 h7
    (fun h => by rw [h, sdiff_self] at h6; simp at h6; omega) h0]
   have t : (X1 ∪ K) ∩ (X2 ∪ K) = K := Finset.ext fun e =>
    ⟨fun h => (mem_union.1 (mem_inter.1 h).1).resolve_left fun x =>
      (mem_union.1 (mem_inter.1 h).2).elim (fun x2 =>
        (disjoint_left.1 hi x x2).elim) fun k => (disjoint_left.1 h5 x k).elim,
     fun k => mem_inter.2 ⟨mem_union_right _ k, mem_union_right _ k⟩⟩
   let C' : Finset V := univ.filter (·.1 ∈ (X1 ∪ K) ∩ (X2 ∪ K))
   have hj : C'.image Subtype.val = K := Finset.ext fun e => by
    simp only [C', t, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨_, _, k, rfl⟩ => k, fun k => ⟨e, mem_union_left _ (mem_union_right _ k), k, rfl⟩⟩
   have h8 : (M.restrict V).IsIndep C' := (k4 M V C').mpr (hj.symm ▸ zm M h3.1 subset_union_right)
   let ψ : {x : U // x ∉ C} ≃ {y : V // y ∉ C'} := {
      toFun := fun z => ⟨⟨z.1.1, if h : z ∈ A then mem_union_left _
        (mem_union_left _ (mem_image_of_mem _ h)) else mem_union_right _
          (mem_union_left _ (mem_image_of_mem _ (by simp [h])))⟩, fun h => by
        obtain ⟨w, hw, he⟩ := mem_image.1 (t ▸ (mem_filter.1 h).2)
        exact z.2 (Subtype.ext he ▸ hJC hw)⟩
      invFun := fun y => ⟨⟨y.1.1, hb y.1.2⟩, fun hC => by
        rcases mem_union.1 y.1.2 with h | h <;>
          rcases mem_union.1 h with h' | hk
        · obtain ⟨v, _, he⟩ := mem_image.1 h'
          exact v.2 ((Subtype.ext he : v.1 = ⟨y.1.1, hb y.1.2⟩).symm ▸ hC)
        · exact y.2 (by simp [C', t, hk])
        · obtain ⟨v, _, he⟩ := mem_image.1 h'
          exact v.2 ((Subtype.ext he : v.1 = ⟨y.1.1, hb y.1.2⟩).symm ▸ hC)
        · exact y.2 (by simp [C', t, hk])⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
   have h9 : IsMatroidIso N ((M.restrict V).contract C') := ⟨ψ, fun B => by
    rw [z7 _ hJC hJi hJc, z7 _ Subset.rfl h8 ((q3 _ C').mp h8).symm, qk, qk,
      ← card_image_of_injective (B.image Subtype.val ∪ J) Subtype.val_injective,
      ← card_image_of_injective (_ ∪ C') Subtype.val_injective,
      image_union, image_union, hj, h0, l]
    have hg : (B.image Subtype.val).image Subtype.val ∪ J.image Subtype.val =
        ((B.map ψ.toEmbedding).image Subtype.val).image Subtype.val ∪ K := by
      ext e; simp only [K, mem_union, mem_image, mem_map, coe_toEmbedding]
      exact or_congr_left ⟨fun ⟨_, ⟨w, hw, e1⟩, e2⟩ => ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, (congrArg
        Subtype.val e1).trans e2⟩,
        fun ⟨_, ⟨_, ⟨w, hw, e1⟩, e2⟩, e3⟩ =>
          ⟨w.1, ⟨w, hw, rfl⟩, (congrArg (fun q => q.1.1) e1).trans ((congrArg Subtype.val e2).trans
            e3)⟩⟩
    rw [hg]⟩
   rw [← qi h9, qi c, whirl_bcCount r hr]
 · let U := I₁ ∪ I₂; let C : Finset U := univ.filter (·.1 ∈ I₁ ∩ I₂)
   let N := (M.restrict U).contract C
   have hn : N.bcCount = 2 ^ r - 1 :=
    (z5 M hl hu hc (fun h => by simp [h] at h6; omega) hm).symm.trans hh
   have ho : (M.restrict U).IsIndep C := (k4 M U C).2 (zm M hl fun _ h => by
             obtain ⟨z, hz, rfl⟩ := mem_image.1 h; exact (mem_inter.1 (mem_filter.1 hz).2).1)
   have hp : C.card = (I₁ ∩ I₂).card := (card_image_of_injective C Subtype.val_injective).symm.trans
    (congrArg Finset.card (Finset.ext fun e => ⟨fun h => by
      obtain ⟨z, hz, rfl⟩ := mem_image.1 h; exact (mem_filter.1 hz).2,
      fun h => mem_image.2 ⟨⟨e, inter_subset_union h⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩⟩))
   have hNr : N.rank = r := by
    rw [g6, f6, hm, (q3 _ C).1 ho, hp]; have := card_sdiff_add_card_inter I₁ I₂; omega
   obtain ⟨A, hA⟩ := (zh N).1 (by omega); obtain ⟨a1, a2⟩ := mem_filter.1 hA
   exact ⟨U, C, (whirl_uniqueness_conjecture hr N hNr (hNr ▸ qj N (by omega))).1 (by
      have hq : A \ (univ \ A) = A := Finset.ext fun z => by simp
      have ht : (A \ (univ \ A)).card = r := by rw [hq, q4 N a1, hNr]
      exact ⟨A, a1, univ \ A, a2, ht, (k8 N a1 a2 (qj N (by omega))
            (by omega) (by omega)).trans hn⟩)⟩

/-! ### Section 8: Exact Basis-Pair `Δ`-Spectra of Wheels and Whirls (Questions 6.4 and 6.5) -/

private theorem cn {E : Type*} [DecidableEq E] [Fintype E] {M1 M2 : FinMatroid E} {I₁ I₂ : Finset E}
  (h : ∀ J : Finset E, J ⊆ I₁ ∪ I₂ → (M1.IsIndep J ↔ M2.IsIndep J)) :
  deltaPair M1 I₁ I₂ = deltaPair M2 I₁ I₂ := by
 unfold deltaPair; congr 2; ext ⟨J1, J2⟩
 simp only [mem_filter, mem_product, qb, and_congr_left_iff]
 rintro ⟨_, hm⟩
 have h1 : J1 ⊆ I₁ ∪ I₂ := fun z hz => mem_union.2
  (Multiset.mem_add.1 (hm ▸ Multiset.mem_add.2 (inl hz)))
 have h2 : J2 ⊆ I₁ ∪ I₂ := fun z hz => mem_union.2
  (Multiset.mem_add.1 (hm ▸ Multiset.mem_add.2 (inr hz)))
 exact and_congr (h J1 h1) (h J2 h2)
private theorem g9 : ∀ k r d (hr : 3 ≤ r), 1 ≤ d → d ≤ r → r - d = k →
    ∀ U K : Finset (Bool × Fin r), K ⊆ U → (wheelMatroid r hr).IsIndep K →
      K.card = r - d → (U \ K).card = 2 * d → (wheelMatroid r hr).rk U = r →
      K ⊆ rimEdges r → rimEdges r ⊆ U →
      let C : Finset U := univ.filter (·.1 ∈ K)
      univ \ (univ.filter fun x : {x : U // x ∉ C} => x.1.1 ∈ rimEdges r) ∈
        (((wheelMatroid r hr).restrict U).contract C).bases →
      (((wheelMatroid r hr).restrict U).contract C).bcCount =
        (if d = 1 then 0 else if d = 2 then 2 else 2 ^ d - 2) := by
 intro k; induction k with
 | zero =>
  intro r d hr hd hdr hk U K hKU hKi hKc hUK hrkU _ _ C _; obtain rfl : d = r := by omega
  have hb : K = ∅ := card_eq_zero.1 (by omega)
  have u4 : U = univ := eq_univ_of_card U (by
    rw [hb, Finset.sdiff_empty] at hUK; rwa [qe])
  rw [if_neg (by omega), if_neg (by omega), ← wheel_bcCount d hr]
  exact qi ⟨{
    toFun := fun w => w.1.1
    invFun := fun e => ⟨⟨e, u4 ▸ mem_univ e⟩, by simp [C, hb]⟩
    left_inv := fun _ => rfl, right_inv := fun _ => rfl }, fun A => by
    rw [ql hr U K hKU hKi hrkU]; refine Eq.to_iff (congrArg (· ∈ (wheelMatroid d hr).bases) ?_)
    ext z; simp only [mem_union, hb, notMem_empty, or_false, mem_image, mem_map, coe_toEmbedding]
    exact ⟨fun ⟨w, hw, he⟩ => ⟨w, hw, he⟩, fun ⟨w, hw, he⟩ => ⟨w, hw, he⟩⟩⟩
 | succ k ih =>
  intro r d hr hd hdr hk U K hKU hKi hKc hUK hrkU h8 u3 C h9
  let N := ((wheelMatroid r hr).restrict U).contract C
  let H' : Finset {x : U // x ∉ C} := univ.filter (·.1.1 ∈ rimEdges r)
  obtain ⟨hNr, hFc⟩ := jl hr hdr U K hKU hKi hKc hUK hrkU; by_cases u5 : d = 1
  · subst u5; rw [if_pos rfl]; refine eq_zero_of_not_pos fun hp => ?_
    have hv : H' ∉ N.bases := fun h => k5 r hr (by
      have heq : H'.image (·.1.1) ∪ K = rimEdges r := Finset.ext fun e => by
        by_cases eK : e ∈ K; · simp [eK, h8 eK]
        exact ⟨fun he => by
            obtain ⟨w, hw, rfl⟩ := mem_image.1 ((mem_union.1 he).resolve_right eK)
            exact (mem_filter.1 hw).2,
          fun he => mem_union_left _ (mem_image.2
            ⟨(⟨⟨e, u3 he⟩, by simp [C, eK]⟩ : {x : U // x ∉ C}),
              mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩)⟩
      exact heq ▸ (ql hr U K hKU hKi hrkU H').mp h)
    obtain ⟨A, hA⟩ := (zh N).1 hp; obtain ⟨h1, h2⟩ := mem_filter.1 hA
    obtain ⟨w, hw⟩ := card_eq_one.1 (show H'.card = 1 by
      have hs := card_sdiff_add_card_eq_card (subset_univ H')
      rw [q4 N h9, hNr, card_univ, hFc] at hs; omega)
    have heq : ∀ B ∈ N.bases, w ∈ B → H' = B := fun B hB ub => hw ▸
      eq_of_subset_of_card_le (singleton_subset_iff.2 ub) (by rw [q4 N hB, hNr]; simp)
    exact if hwA : w ∈ A then hv (heq A h1 hwA ▸ h1)
      else hv (heq _ h2 (mem_sdiff.2 ⟨mem_univ w, hwA⟩) ▸ h2)
  obtain ⟨⟨b0, i₀⟩, heK⟩ := card_pos.1 (by rw [hKc]; omega)
  cases (mem_filter.1 (h8 heK)).2
  have u6 : ¬ ((true, i₀) ∈ U ∧ (true, q7 i₀) ∈ U) := fun ⟨h1, h2⟩ =>
    k9 r hr i₀ ⟨_, (ql hr U K hKU hKi hrkU _).1 h9, fun z hz => by
        have mk : ∀ j, (true, j) ∈ U → (true, j) ∈ (univ \ H').image (·.1.1) := fun j hj =>
          mem_image.2 ⟨⟨⟨(true, j), hj⟩, fun c => by
            simpa [rimEdges] using h8 (mem_filter.1 c).2⟩, by simp [H', rimEdges], rfl⟩
        simp only [z9, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl
        exacts [mem_union_left _ (mk i₀ h1), mem_union_right _ heK, mem_union_left _ (mk _ h2)]⟩
  let i0 : Fin r := ⟨0, by omega⟩
  let e0 : Bool × Fin r := (false, i0); let f0 : Bool × Fin r := (true, i0)
  have hg : ∀ b, zp r i₀ (b, i₀) = (b, i0) := fun b => Prod.ext rfl (Fin.ext (by
    change (i₀.1 + r - i₀.1) % r = 0; rw [show i₀.1 + r - i₀.1 = r by omega, mod_self]))
  have u7 : zp r i₀ (true, q7 i₀) = (true, ⟨1, by omega⟩) := Prod.ext rfl (Fin.ext (by
    dsimp only [zp, q7, coe_fn_mk]; by_cases h1 : i₀.1 + 1 < r
    · rw [mod_eq_of_lt h1, show i₀.1 + 1 + r - i₀.1 = r + 1 by omega,
        add_mod_left, mod_eq_of_lt (by omega)]
    · rw [show i₀.1 + 1 = r by omega, mod_self, show 0 + r - i₀.1 = 1 by omega,
        mod_eq_of_lt (by omega)]))
  let α := if (true, i₀) ∈ U then (zp r i₀).trans (qv r hr) else zp r i₀
  have hαb : ∀ z, (α z).1 = z.1 := fun ⟨b, _⟩ => by
    dsimp only [α]; split_ifs; exacts [by cases b <;> rfl, rfl]
  have hαm : ∀ B, B ∈ (wheelMatroid r hr).bases ↔
      B.map α.toEmbedding ∈ (wheelMatroid r hr).bases := fun B => by
    dsimp only [α]; split_ifs
    · exact (cl hr i₀ B).trans ((jj r hr _).trans (by rw [Finset.map_map]; rfl))
    · exact cl hr i₀ B
  have hαe : α (false, i₀) = e0 := by
    dsimp only [α]; split_ifs
    · change qv r hr (zp r i₀ (false, i₀)) = _; rw [hg]; simp [qv, e0, i0]
    · exact hg false
  let U1 := U.map α.toEmbedding; let K1 := K.map α.toEmbedding
  have he0K : e0 ∈ K1 := hαe ▸ mem_map_of_mem _ heK; have hf0n : f0 ∉ U1 := fun hf => by
    obtain ⟨z, zU, ze⟩ := mem_map.1 hf; change α z = f0 at ze
    dsimp only [α] at ze; split_ifs at ze with h2
    · have u8 : qv r hr (true, ⟨1, by omega⟩) = f0 := by simp [qv, f0, i0]
      exact u6 ⟨h2, (zp r i₀).injective
        (((qv r hr).injective (ze.trans u8.symm)).trans u7.symm) ▸ zU⟩
    · exact h2 ((zp r i₀).injective (ze.trans (hg true).symm) ▸ zU)
  have hy : e0 ≠ f0 := by simp [e0, f0]
  let toS (S : Finset (Bool × Fin r)) : Finset {z : Bool × Fin r // z ≠ e0 ∧ z ≠ f0} :=
    univ.filter (·.1 ∈ S)
  have o : ∀ S, e0 ∈ S → f0 ∉ S → insert e0 ((toS S).image Subtype.val) = S := fun S he hf => by
      ext z; by_cases z1 : z = e0; · subst z1; simp [he]
      by_cases z2 : z = f0; · subst z2; simp [toS, hy.symm, hf]
      simp [toS, z1, z2]
  have h3 : ∀ S, S ∈ ((wheelMatroid r hr).cdMinor e0 f0).bases ↔
      insert e0 (S.image Subtype.val) ∈ (wheelMatroid r hr).bases :=
    qr _ hy (q5 _ (zl r hr) e0) fun h => by have := ka r hr _ h; simp at this
  by_cases u9 : r = 3
  · subst u9; have ua : d = 2 := by omega
    subst ua; simp only [show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
    have h5 : K1 = {e0} := (eq_of_subset_of_card_le (by simp [he0K])
      (by rw [card_map, hKc]; simp)).symm
    have hh : U1 = univ.erase f0 := eq_of_subset_of_card_le
      (fun z hz => mem_erase.2 ⟨fun h => hf0n (h ▸ hz), mem_univ z⟩) (by
        have := card_sdiff_add_card_eq_card hKU; rw [card_erase_of_mem (mem_univ f0), card_univ,
          qe, card_map]; omega)
    refine (qi ⟨{
      toFun := fun w => ⟨α w.1.1, fun h => w.2 (by
          have : α w.1.1 ∈ K1 := h ▸ he0K; simpa [C, K1, mem_map_equiv] using this),
        fun h => hf0n (by have hm : α w.1.1 ∈ U1 := mem_map_of_mem _ w.1.2; rwa [h] at hm)⟩
      invFun := fun w => ⟨⟨α.symm w.1, by
          have : w.1 ∈ U1 := hh.symm ▸ mem_erase.2 ⟨w.2.2, mem_univ _⟩
          simpa [U1, mem_map_equiv] using this⟩,
        fun h => w.2.1 (mem_singleton.1 (h5 ▸ (show w.1 ∈ K1 by
          simpa [K1, mem_map_equiv] using (mem_filter.1 h).2)))⟩
      left_inv := fun w => Subtype.ext (Subtype.ext (α.symm_apply_apply w.1.1))
      right_inv := fun w => Subtype.ext (α.apply_symm_apply w.1) }, fun A => ?_⟩).trans
      (fa hr)
    rw [ql hr U K hKU hKi hrkU, hαm, h3, Finset.map_union]
    refine Eq.to_iff (congrArg (· ∈ _) (Finset.ext fun z => ?_))
    have u0 : z ∈ K1 ↔ z = e0 := by rw [h5, mem_singleton]
    change z ∈ _ ∪ K1 ↔ z ∈ insert e0 _; rw [mem_union, mem_insert]
    exact ⟨fun h => h.elim (fun h1 => by
        obtain ⟨a, ha, e2⟩ := mem_map.1 h1; obtain ⟨w, hw, e1⟩ := mem_image.1 ha
        exact inr (mem_image.2 ⟨_, mem_map_of_mem _ hw, by change α w.1.1 = z; rwa [e1]⟩))
      (fun h2 => inl (u0.1 h2)),
      fun h => h.elim (fun h1 => inr (u0.2 h1)) fun h2 => by
        obtain ⟨_, hw, e2⟩ := mem_image.1 h2; obtain ⟨w, hwA, e1⟩ := mem_map.1 hw
        exact inl (mem_map.2 ⟨w.1.1, mem_image_of_mem _ hwA, (congrArg Subtype.val e1).trans e2⟩)⟩
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have q : 3 ≤ m := by omega
    obtain ⟨β, hβb, hβm⟩ := j3 q
    have u1 : ∀ S : Finset {z : Bool × Fin (m + 1) // z ≠ e0 ∧ z ≠ f0},
        insert e0 (S.image Subtype.val) ∈ (wheelMatroid (m + 1) hr).bases ↔
        S.map β.toEmbedding ∈ (wheelMatroid m q).bases := fun S => (h3 S).symm.trans (hβm S)
    let U2 := (toS U1).map β.toEmbedding; let K2 := (toS K1).map β.toEmbedding
    have l : K2 ⊆ U2 := map_subset_map.2 fun w hw => mem_filter.2
      ⟨mem_univ w, map_subset_map.2 hKU (mem_filter.1 hw).2⟩
    have hi : ∀ (A : Finset {x : U // x ∉ C}),
        let S := (A.image (·.1.1) ∪ K).map α.toEmbedding
        e0 ∈ S ∧ f0 ∉ S ∧ toS S ⊆ toS U1 ∧ toS K1 ⊆ toS S := fun A =>
      ⟨map_subset_map.2 subset_union_right he0K, fun h => hf0n (map_subset_map.2 (union_subset
         (fun _ hz => by obtain ⟨w, _, rfl⟩ := mem_image.1 hz; exact w.1.2) hKU) h),
       fun _ h => mem_filter.2 ⟨mem_univ _, map_subset_map.2
         (union_subset (fun _ hz => by obtain ⟨w, _, rfl⟩ := mem_image.1 hz; exact w.1.2)
           hKU) (mem_filter.1 h).2⟩,
       fun _ h => mem_filter.2 ⟨mem_univ _, map_subset_map.2 subset_union_right (mem_filter.1 h).2⟩⟩
    obtain ⟨eB, fB, sBU, sKB⟩ := hi (univ \ H')
    have h0 : (toS _).map β.toEmbedding ∈ (wheelMatroid m q).bases := (u1 _).1
      ((o _ eB fB).symm ▸ (hαm _).1 ((ql hr U K hKU hKi hrkU _).1 h9))
    have h6 : (wheelMatroid m q).IsIndep K2 := ⟨_, h0, map_subset_map.2 sKB⟩
    have h7 : (wheelMatroid m q).rk U2 = m := le_antisymm ((z6 _ U2).trans_eq (qa m q))
        ((((q4 _ h0).trans (qa m q)).symm.trans ((q3 _ _).1 ⟨_, h0, Subset.rfl⟩).symm).le.trans
          (zw (wheelMatroid m q) (map_subset_map.2 sBU)))
    have u2 : ∀ {S}, e0 ∈ S → f0 ∉ S → ((toS S).map β.toEmbedding).card + 1 = S.card :=
      fun {S} he hf => by
        have hc := congrArg Finset.card (o S he hf); rw [card_insert_of_notMem (fun h => by
            obtain ⟨w, _, e⟩ := mem_image.1 h; exact w.2.1 e),
          card_image_of_injective _ Subtype.val_injective,
          ← card_map β.toEmbedding] at hc
        exact hc
    have hl : K2.card = m - d := by
      have h : K2.card + 1 = K.card :=
        (u2 he0K fun h => hf0n (map_subset_map.2 hKU h)).trans (card_map _)
      omega
    have hn : (U2 \ K2).card = 2 * d := by
      have s1 : (U \ K).card + K.card = U.card := card_sdiff_add_card_eq_card hKU
      have s2 : (U2 \ K2).card + K2.card = U2.card := card_sdiff_add_card_eq_card l
      have c1 : U2.card + 1 = U.card := (u2 (map_subset_map.2 hKU he0K) hf0n).trans (card_map _)
      omega
    have ho : K2 ⊆ rimEdges m := fun _ hz => by
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hz; obtain ⟨a, ha, he⟩ := mem_map.1 (mem_filter.1 hw).2
      exact mem_filter.2 ⟨mem_univ _, (hβb w).1.trans (he ▸ (hαb a).trans (mem_filter.1 (h8 ha)).2)⟩
    have hq : rimEdges m ⊆ U2 := fun z hz => mem_map.2 ⟨β.symm z,
      mem_filter.2 ⟨mem_univ _, mem_map.2 ⟨α.symm (β.symm z).1, u3 (mem_filter.2 ⟨mem_univ _, by
          rw [← hαb, α.apply_symm_apply, ← (hβb _).1, β.apply_symm_apply]
          exact (mem_filter.1 hz).2⟩), α.apply_symm_apply _⟩⟩, β.apply_symm_apply z⟩
    let C2 : Finset U2 := univ.filter (·.1 ∈ K2)
    let γ : {x : U // x ∉ C} ≃ {u : U2 // u ∉ C2} := {
        toFun := fun w =>
          let sw : {z : Bool × Fin (m + 1) // z ≠ e0 ∧ z ≠ f0} := ⟨α w.1.1, fun h => w.2 (by
               have : α w.1.1 ∈ K1 := h ▸ he0K; simpa [C, K1, mem_map_equiv] using this),
            fun h => hf0n (h ▸ mem_map_of_mem _ w.1.2)⟩
          ⟨⟨β sw, mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, mem_map_of_mem _ w.1.2⟩)⟩,
            fun h => w.2 (by
              obtain ⟨t, ht, het⟩ := mem_map.1 (mem_filter.1 h).2
              have h' : sw ∈ toS K1 := β.injective het ▸ ht
              simpa [C, toS, sw, K1, mem_map_equiv] using h')⟩
        invFun := fun u => ⟨⟨α.symm (β.symm u.1.1).1, by
            obtain ⟨sw, hsw, he⟩ := mem_map.1 u.1.2
            rw [← he]; change α.symm (β.symm (β sw)).1 ∈ U; rw [β.symm_apply_apply]
            simpa [U1, mem_map_equiv] using (mem_filter.1 hsw).2⟩,
          fun h => u.2 (mem_filter.2 ⟨mem_univ _, mem_map.2
            ⟨β.symm u.1.1, mem_filter.2 ⟨mem_univ _, by
              simpa [K1, mem_map_equiv] using (mem_filter.1 h).2⟩,
             β.apply_symm_apply _⟩⟩)⟩
        left_inv := fun w => Subtype.ext (Subtype.ext (by
          change α.symm (β.symm (β _)).1 = _; rw [β.symm_apply_apply, α.symm_apply_apply]))
        right_inv := fun u => Subtype.ext (Subtype.ext
          ((congrArg β (Subtype.ext (α.apply_symm_apply _))).trans (β.apply_symm_apply _))) }
    have hγm : ∀ A, A ∈ N.bases ↔ A.map γ.toEmbedding ∈ (((wheelMatroid m q).restrict U2).contract
      C2).bases := fun A => by
      obtain ⟨eA, fA, _, _⟩ := hi A; rw [ql hr U K hKU hKi hrkU, hαm, ← o _ eA fA, u1,
        ql q U2 K2 l h6 h7]
      refine Eq.to_iff (congrArg (· ∈ _) (Finset.ext fun z => ⟨fun hz => by
        obtain ⟨sw, hsw, rfl⟩ := mem_map.1 hz; obtain ⟨a, ha, he⟩ := mem_map.1 (mem_filter.1 hsw).2
        rcases mem_union.1 ha with h1 | hk'
        · obtain ⟨w, hw, rfl⟩ := mem_image.1 h1
          exact mem_union_left _ (mem_image.2 ⟨γ w, mem_map_of_mem _ hw,
            congrArg β (Subtype.ext he)⟩)
        · exact mem_union_right _ (mem_map_of_mem _
            (mem_filter.2 ⟨mem_univ _, he ▸ mem_map_of_mem _ hk'⟩)),
        fun hz => by
        rcases mem_union.1 hz with h1 | h2
        · obtain ⟨_, hw, rfl⟩ := mem_image.1 h1
          obtain ⟨w, hwA, rfl⟩ := mem_map.1 hw; exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _,
            mem_map_of_mem _ (mem_union_left _ (mem_image_of_mem _ hwA))⟩)
        · obtain ⟨sw, hsw, rfl⟩ := mem_map.1 h2
          exact mem_map_of_mem _ ((hi A).2.2.2 hsw)⟩))
    refine (qi ⟨γ, hγm⟩).trans (ih m d q hd (by omega) (by omega) U2 K2 l h6 hl hn h7 ho hq ?_)
    have hu : univ \ univ.filter (fun x : {x : U2 // x ∉ C2} => x.1.1 ∈ rimEdges m) =
        (univ \ H').map γ.toEmbedding := by
      ext u; obtain ⟨w, rfl⟩ := γ.surjective u
      simp only [mem_sdiff, mem_univ, true_and, mem_filter,
        mem_map_equiv, symm_apply_apply, H', rimEdges]
      exact not_congr (by change (β _).1 = false ↔ w.1.1.1 = false; rw [(hβb _).1]; exact Eq.to_iff
                           (congrArg (· = false) (hαb w.1.1)))
    rw [hu]; exact (hγm _).1 h9
private theorem fb {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) (hdr : d ≤ r)
   (U K : Finset (Bool × Fin r)) (h3 : K ⊆ U) (h5 : (wheelMatroid r hr).IsIndep K)
   (h8 : K.card = r - d) (ho : (U \ K).card = 2 * d) (o : (wheelMatroid r hr).rk U = r)
   (hh : K ⊆ rimEdges r) (h6 : rimEdges r ⊆ U) :
   let C : Finset U := univ.filter (·.1 ∈ K)
   let N := ((wheelMatroid r hr).restrict U).contract C
   let H' : Finset {x : U // x ∉ C} := univ.filter (·.1.1 ∈ rimEdges r)
   if univ \ H' ∈ N.bases then
     N.bcCount = (if d = 1 then 0 else if d = 2 then 2 else 2 ^ d - 2)
   else N.bcCount = 0 ∨ N.bcCount = 2 ^ (d - 1) := by
 intro C N H'; by_cases hj : univ \ H' ∈ N.bases
 · rw [if_pos hj]
   exact g9 (r - d) r d hr hd hdr rfl U K h3 h5 h8 ho o hh h6 hj
 obtain ⟨hNr, hFc⟩ := jl hr hdr U K h3 h5 h8 ho o; rw [if_neg hj]
 by_cases h0 : N.bcCount = 0; · exact inl h0
 right; have hp := Nat.pos_of_ne_zero h0
 by_cases ui : d = 1; · subst ui; exact j4 N hNr hFc hp
 let q := kh (wheelEnds r) K; let S := (univ.image q).erase (q none)
 have up : S.card = d := by
   obtain ⟨B, hB, hKB⟩ := h5; obtain ⟨hBc, u3⟩ := (qh r hr B).1 hB; have ub := c9 (wheelEnds r) hKB
     (by rw [card_option, Fintype.card_fin, hBc]) u3
   have hc := card_erase_add_one (mem_image_of_mem q (mem_univ none))
   rw [card_option, Fintype.card_fin, h8] at ub; change (univ.image q).card + (r - d) = r + 1 at ub
   change S.card + 1 = (univ.image q).card at hc; omega
 have uc : ∀ i, q (some i) ≠ q none := fun i h => by
   suffices ∀ u v, ReflTransGen (gAdj (wheelEnds r) K) u v → (u = none ↔ v = none) from
     by cases (this _ _ (qf.1 h)).2 rfl
   intro u v huv; induction huv with
   | refl => exact Iff.rfl
   | tail _ hs ih =>
     obtain ⟨⟨b, m⟩, hf, hfp⟩ := hs; cases (mem_filter.1 (hh hf)).2; rcases hfp with h1 | h1 <;>
       exact ⟨fun hu => by have := ih.1 hu; simp [← (mk.inj h1).1, ← (mk.inj h1).2] at this,
        fun hv => by simp [← (mk.inj h1).1, ← (mk.inj h1).2] at hv⟩
 obtain ⟨C0, hC0S, hnsp⟩ : ∃ C0 ∈ S, ∀ i, (true, i) ∈ U → q (some i) ≠ C0 :=
   of_not_not fun ua => hj ((ql hr U K h3 h5 o _).2 ((qh r hr _).2 ⟨by
       have hdj : ∀ A : Finset {x : U // x ∉ C}, (A.image (·.1.1) ∪ K).card = A.card + (r - d) :=
        fun A => by
         rw [card_union_of_disjoint (disjoint_left.2 fun _ h k => by
          obtain ⟨w, _, rfl⟩ := mem_image.1 h; exact w.2 (by simp [C, k])),
          card_image_of_injective A fun _ _ h => Subtype.ext (Subtype.ext h), h8]
       have uj : H'.image (·.1.1) ∪ K = rimEdges r := Finset.ext fun e => by
        by_cases eK : e ∈ K; · simp [eK, hh eK]
        exact ⟨fun he => by
           obtain ⟨w, hw, rfl⟩ := mem_image.1 ((mem_union.1 he).resolve_right eK)
           exact (mem_filter.1 hw).2,
          fun he => mem_union_left _ (mem_image.2
           ⟨(⟨⟨e, h6 he⟩, by simp [C, eK]⟩ : {x : U // x ∉ C}),
             mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩)⟩
       have := (hdj H').symm.trans ((congrArg Finset.card uj).trans (qz r))
       rw [hdj, card_sdiff_of_subset (subset_univ H'), card_univ, hFc]; omega,
       k6 none fun
        | none => .refl
        | some j => by
          obtain ⟨i, hiU, hiq⟩ : ∃ i, (true, i) ∈ U ∧ q (some i) = q (some j) :=
           of_not_not fun hn => ua ⟨q (some j), mem_erase.2
             ⟨uc j, mem_image_of_mem q (mem_univ _)⟩, fun i hi h => hn ⟨i, hi, h⟩⟩
          exact (ReflTransGen.single ⟨(true, i), mem_union_left _
           (mem_image.2 ⟨(⟨⟨(true, i), hiU⟩, fun c => by
             simpa [rimEdges] using hh (mem_filter.1 c).2⟩ : {x : U // x ∉ C}),
            mem_sdiff.2 ⟨mem_univ _, fun c =>
              Bool.noConfusion (mem_filter.1 (mem_filter.1 c).2).2⟩, rfl⟩),
           inl rfl⟩).trans
           (zt subset_union_right (qf.1 hiq))⟩))
 obtain ⟨_, hC1⟩ := card_pos.1 (show 0 < (S.erase C0).card by
   rw [card_erase_of_mem hC0S]; omega)
 obtain ⟨_ | h₀, _, rfl⟩ := mem_image.1 (mem_of_mem_erase (mem_of_mem_erase hC1))
 · exact (ne_of_mem_erase (mem_of_mem_erase hC1) rfl).elim
 have l : q (some h₀) ≠ C0 := ne_of_mem_erase hC1
 let CF : Finset (Fin r) := univ.filter fun m => q (some m) = C0
 have ud : CF.Nonempty := by
   obtain ⟨_ | a, _, ha⟩ := mem_image.1 (mem_of_mem_erase hC0S)
   exacts [(ne_of_mem_erase hC0S ha.symm).elim, ⟨a, by simp [CF, ha]⟩]
 obtain ⟨b, u4, hbM⟩ := mem_image.1 (max'_mem (CF.image (z4 h₀)) (ud.image _))
 obtain ⟨a, u5, ham⟩ := mem_image.1 (min'_mem (CF.image (z4 h₀)) (ud.image _))
 have hq : q (some b) = C0 := (mem_filter.1 u4).2; have h9 : q (some a) = C0 := (mem_filter.1 u5).2
 have h7 : ∀ {m}, q (some m) = C0 → z4 h₀ a ≤ z4 h₀ m ∧ z4 h₀ m ≤ z4 h₀ b := fun hm =>
   ⟨ham ▸ min'_le _ _ (mem_image_of_mem _ (by simp [CF, hm])),
    hbM ▸ Finset.le_max' _ _ (mem_image_of_mem _ (by simp [CF, hm]))⟩
 have ue : q (some (q7 b)) ≠ C0 := fun h => by
   have := (h7 h).2; have := ju (by omega) h₀ b fun e => l (e ▸ hq); omega
 have uk : q (some (qw a)) ≠ C0 := fun h => if p0 : qw a = h₀ then l (p0 ▸ h) else by
     have := (h7 h).1; have := ju (by omega) h₀ (qw a) p0
     rw [zq (by omega) a] at this; omega
 have uf : b ≠ qw a := fun h => ue (by rw [h, zq (by omega) a]; exact h9)
 have hb : ∀ m, z4 h₀ a ≤ z4 h₀ m → z4 h₀ m < z4 h₀ b → (false, m) ∈ K := fun m h1 h2 => by
   obtain ⟨_, _, x', y', hm⟩ := cj hr K h₀ (qf.1 (h9.trans hq.symm))
     (uc a) fun h => l (h.symm.trans h9)
   cases Option.some.inj x'; cases Option.some.inj y'
   exact hm m (min_le_of_left_le h1) (lt_max_of_lt_right h2)
 have t : ∀ {u v} {e : Bool × Fin r}, e ∈ K →
     (wheelEnds r e = (u, v) ∨ wheelEnds r e = (v, u)) → q u = q v :=
   fun {_ _ e} he hp => qf.2 (ReflTransGen.single ⟨e, he, hp⟩)
 let e1 : Bool × Fin r := (false, b); let e2 : Bool × Fin r := (false, qw a)
 have hl : e1 ∉ K := fun k => ue ((t k (inr rfl)).trans hq)
 have ht : e2 ∉ K := fun k => uk ((t k (inl rfl)).trans
   (show q (some (q7 (qw a))) = C0 from (zq (by omega) a).symm ▸ h9))
 have hy : ∀ f ∈ U, f ≠ e1 → f ≠ e2 →
     (q (wheelEnds r f).1 = C0 ↔ q (wheelEnds r f).2 = C0) := fun ⟨bl, m⟩ hf h1 h2 => by
   cases bl
   · refine ⟨fun hm => of_not_not fun hn => hn
       ((t (e := (false, m)) (hb m (h7 hm).1 (lt_of_le_of_ne (h7 hm).2
        fun e => h1 (Prod.ext rfl (gr h₀ e)))) (inr rfl)).trans hm),
       fun hn => of_not_not fun hm => hm ((t (e := (false, m)) (hb m ?_ ?_) (inl rfl)).trans hn)⟩
     all_goals
       have u0 : z4 h₀ a < z4 h₀ (q7 m) := lt_of_le_of_ne (h7 hn).1 fun e => h2 (Prod.ext rfl (by
          have := congrArg qw (gr h₀ e.symm); rwa [kg (by omega) m] at this))
       have ul : m ≠ h₀ := fun e => by
        subst e; dsimp only [z4, q7] at u0; by_cases um : m.1 + 1 < r
        · rw [mod_eq_of_lt um, show m.1 + 1 + r - (m.1 + 1) = r by omega, mod_self] at u0; omega
        · rw [show m.1 + 1 = r by omega, mod_self, Nat.zero_add, Nat.sub_self, Nat.zero_mod] at u0;
          omega
       have uq : z4 h₀ (q7 m) ≤ z4 h₀ b := (h7 hn).2; have ur := ju (by omega) h₀ m ul; omega
   · exact iff_of_false (Ne.symm (ne_of_mem_erase hC0S)) (hnsp m hf)
 let x : {z : U // z ∉ C} := ⟨⟨e1, h6 (by simp [rimEdges, e1])⟩, by simp [C, hl]⟩
 let y : {z : U // z ∉ C} := ⟨⟨e2, h6 (by simp [rimEdges, e2])⟩, by simp [C, ht]⟩
 have hxy : x ≠ y := fun h => uf (mk.inj (congrArg (·.1.1) h)).2
 have u1 : N.IsCocircuit {x, y} := ⟨fun ⟨A, hA, hg⟩ => by
   obtain ⟨_, hco⟩ := (qh r hr _).1 ((ql hr U K h3 h5 o _).1 ((q9 N A).1 hA))
   suffices ∀ u v, ReflTransGen (gAdj (wheelEnds r)
       ((univ \ A).image (·.1.1) ∪ K)) u v → (q u = C0 ↔ q v = C0) from
     ne_of_mem_erase hC0S ((this none (some a) (hco _ _)).2 h9).symm
   intro u v huv; induction huv with
   | refl => exact Iff.rfl
   | tail _ hs ih =>
     obtain ⟨f, hf, hfp⟩ := hs
     have ug : ∀ (w : {z : U // z ∉ C}), w ∈ A → w.1.1 ∉ K → f ≠ w.1.1 := fun w wA wK he => by
       subst he; rcases mem_union.1 hf with h | k; swap; · exact wK k
       obtain ⟨w', hw', he⟩ := mem_image.1 h
       exact (mem_sdiff.1 hw').2 (Subtype.ext (Subtype.ext he) ▸ wA)
     have hc' := hy f ((mem_union.1 hf).elim
       (fun h => by obtain ⟨w, _, rfl⟩ := mem_image.1 h; exact w.1.2) fun k => h3 k)
       (ug x (hg (by simp)) hl) (ug y (hg (by simp)) ht)
     rcases hfp with h1 | h1 <;> rw [h1] at hc'
     exacts [ih.trans hc', ih.trans hc'.symm],
   fun z hz => by
     have uh := jt N.dual ((ki N).symm ▸ hp); rcases mem_insert.1 hz with rfl | hz'
     · rw [erase_insert (by simp [hxy])]; exact uh y
     · rw [mem_singleton.1 hz', pair_comm, erase_insert (by simp [hxy.symm])]; exact uh x⟩
 have un : N.bcCount = 2 * (N.cdMinor x y).bcCount :=
   gj N (hNr.symm ▸ hFc) (by rw [hNr]; omega) hxy u1
 obtain ⟨u6, u7, u8, u9⟩ := fo hr U K h3 h5 o hp x y hxy; have u2 := j0 hr (by omega : 1 ≤ d - 1)
   (by omega) (U.erase e2) (insert e1 K) u8 u6
   (by rw [card_insert_of_notMem hl, h8]; omega) (by
     have hsd' : U.erase e2 \ insert e1 K = ((U \ K).erase e2).erase e1 := Finset.ext fun z => by
       by_cases z1 : z = e1 <;> by_cases z2 : z = e2 <;> simp [z1, z2, and_comm]
     rw [hsd', card_erase_of_mem (mem_erase.2 ⟨fun h => uf (mk.inj h).2,
        mem_sdiff.2 ⟨h6 (by simp [rimEdges, e1]), hl⟩⟩),
       card_erase_of_mem (mem_sdiff.2 ⟨h6 (by simp [rimEdges, e2]), ht⟩),
       ho]; omega)
   u7 fun ⟨_, h2⟩ => (mem_erase.1 (h2 (by simp [rimEdges, e2]))).1 rfl
 have uo : (N.cdMinor x y).bcCount = 0 ∨ (N.cdMinor x y).bcCount = 2 ^ (d - 1 - 1) :=
   (qi u9).symm ▸ u2
 rw [un, uo.resolve_left (by omega), show d - 1 = d - 1 - 1 + 1 by omega, pow_succ']; rfl
private theorem ga {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) (hdr : d ≤ r)
   (U K : Finset (Bool × Fin r)) (c : K ⊆ U) (o : (wheelMatroid r hr).IsIndep K)
   (h3 : K.card = r - d) (h8 : (U \ K).card = 2 * d) (q : (wheelMatroid r hr).rk U = r)
   (h9 : K ⊆ rimEdges r) (h5 : rimEdges r ⊆ U) :
   let C : Finset U := univ.filter (·.1 ∈ K)
   let NW := ((wheelMatroid r hr).restrict U).contract C
   (((whirlMatroid r hr).restrict U).contract C).bcCount =
     if univ \ (univ.filter fun x : {x : U // x ∉ C} => x.1.1 ∈ rimEdges r) ∈
       NW.bases then NW.bcCount + 1 else NW.bcCount := by
 intro C NW; let NWh := ((whirlMatroid r hr).restrict U).contract C
 let H' : Finset {x : U // x ∉ C} := univ.filter (·.1.1 ∈ rimEdges r)
 obtain ⟨_, hFc⟩ := jl hr hdr U K c o h3 h8 q
 have hCi' : C.image Subtype.val = K := Finset.ext fun e =>
   ⟨fun h => by obtain ⟨z, hz, rfl⟩ := mem_image.1 h; exact (mem_filter.1 hz).2,
    fun h => mem_image.2 ⟨⟨e, c h⟩, by simp [C, h], rfl⟩⟩
 have hCi : ((whirlMatroid r hr).restrict U).IsIndep C := (k4 _ U C).2
   (let ⟨B, hB, hs⟩ := o; hCi'.symm ▸ ⟨B, mem_insert_of_mem hB, hs⟩)
 have t : (whirlMatroid r hr).rk U = r := le_antisymm ((z6 _ U).trans_eq (qy r hr)) (by
     have h := zw (whirlMatroid r hr) h5; rw [(q3 (whirlMatroid r hr) (rimEdges r)).1
       ⟨_, mem_insert_self _ _, Subset.rfl⟩, qz] at h; exact h)
 have l : ∀ A : Finset {x : U // x ∉ C}, A.image (·.1.1) ∪ K = rimEdges r ↔ A = H' := fun A =>
   ⟨fun he => Finset.ext fun w => ⟨fun hw => mem_filter.2 ⟨mem_univ _,
       he ▸ mem_union_left _ (mem_image_of_mem _ hw)⟩,
     fun hw => by
       obtain ⟨w', hw', e⟩ := mem_image.1 ((mem_union.1
        (he.symm ▸ (mem_filter.1 hw).2)).resolve_right fun k => w.2 (by simp [C, k]))
       exact Subtype.ext (Subtype.ext e) ▸ hw'⟩,
    fun h => h ▸ Finset.ext fun e => if eK : e ∈ K then by
      simp [eK, h9 eK]
      else ⟨fun h => by
            obtain ⟨w, hw, rfl⟩ := mem_image.1 ((mem_union.1 h).resolve_right eK)
            exact (mem_filter.1 hw).2,
          fun h => mem_union_left _ (mem_image.2
           ⟨⟨⟨e, h5 h⟩, by simp [C, eK]⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)⟩⟩
 have hb : NWh.bases = insert H' NW.bases := Finset.ext fun A => by
   have h1 := q6 (whirlMatroid r hr) (A.image (·.1.1) ∪ K); rw [qy r hr] at h1
   rw [mem_insert, z7 _ Subset.rfl hCi ((q3 _ C).1 hCi).symm,
     qk, ← card_image_of_injective (A.image Subtype.val ∪ C) Subtype.val_injective,
     image_union, hCi', image_image,
     show A.image (Subtype.val ∘ Subtype.val) = A.image (·.1.1) from rfl,
     t, ← h1, q8, l, ql hr U K c o q]
 have h0 : H' ∉ NW.bases := fun h => k5 r hr ((l H').mpr rfl ▸ (ql hr U K c o q H').mp h)
 have h6 := Finset.sdiff_sdiff_eq_self (subset_univ H')
 have h7 : ∀ A, univ \ A = H' ↔ A = univ \ H' := fun A =>
   ⟨fun h => by rw [← h, Finset.sdiff_sdiff_eq_self (subset_univ A)], fun h => h ▸ h6⟩
 have h1 : 2 * NWh.bcCount = NWh.baseCobase.card := qn NWh (by rw [hFc]; omega)
 have h2 : 2 * NW.bcCount = NW.baseCobase.card := qn NW (by rw [hFc]; omega)
 split_ifs with hsp
 · have hne : H' ≠ univ \ H' := fun h => h0 (h.symm ▸ hsp)
   rw [show NWh.baseCobase = insert H' (insert (univ \ H') NW.baseCobase) by
       ext A; simp only [FinMatroid.baseCobase, mem_filter, hb, mem_insert, h7]
       exact ⟨fun ⟨a, b⟩ => a.elim (fun h => inl h) fun ha =>
         b.elim (inr ∘ inl) fun hb' => inr (inr ⟨ha, hb'⟩),
        by
          rintro (rfl | rfl | ⟨ha, hb'⟩)
          exacts [⟨inl rfl, inr hsp⟩, ⟨inr hsp, inl rfl⟩, ⟨inr ha, inr hb'⟩]⟩,
     card_insert_of_notMem (by simp [FinMatroid.baseCobase, hne, h0]),
     card_insert_of_notMem (by simp [FinMatroid.baseCobase, h6, h0])] at h1
   change NWh.bcCount = NW.bcCount + 1; omega
 · rw [show NWh.baseCobase = NW.baseCobase by
     ext A; simp only [FinMatroid.baseCobase, mem_filter, hb, mem_insert, h7]
     refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ⟨inr a, inr b⟩⟩
     have hne : H' ≠ univ \ H' := fun h => by
       have hc := congrArg Finset.card ((l H').mpr rfl)
       rw [card_union_of_disjoint (disjoint_left.2 fun _ m k => by
         obtain ⟨w, _, rfl⟩ := mem_image.1 m; exact w.2 (by simp [C, k])),
        card_image_of_injective H' fun _ _ e => Subtype.ext (Subtype.ext e),
        qz, h3] at hc
       obtain ⟨w, hw⟩ := card_pos.1 (show 0 < H'.card by change H'.card + _ = _ at hc; omega)
       exact (mem_sdiff.1 (h ▸ hw)).2 hw
     exact ⟨a.resolve_left fun h => hsp (by
        have hb' := b.resolve_left fun h' => hne (h.symm.trans h'); rwa [h] at hb'),
       b.resolve_left fun h => hsp (by
        have ha' := a.resolve_left fun h' => hne (h'.symm.trans h); rwa [h] at ha')⟩] at h1
   change NWh.bcCount = NW.bcCount; omega
private theorem g3 {r a b : ℕ} (hb : b ≤ r) :
  (univ.filter fun i : Fin r => a ≤ i.1 ∧ i.1 < b).card = b - a :=
 (card_bij (fun i _ => i.1 - a)
  (fun i hi => Finset.mem_range.2 (by have := (mem_filter.1 hi).2; omega))
  (fun x h1 y h2 h => Fin.ext (by
   have := (mem_filter.1 h1).2; have := (mem_filter.1 h2).2; omega))
  fun m hm => ⟨⟨m + a, by have := Finset.mem_range.1 hm; omega⟩,
   mem_filter.2 ⟨mem_univ _, by dsimp only; have := Finset.mem_range.1 hm; omega⟩,
   by dsimp only; omega⟩).trans (Finset.card_range _)
private theorem fw {r a b : ℕ} (_ : a ≤ b) (hb : b ≤ r) :
  (univ.filter fun i : Fin r => i.1 < a ∨ b ≤ i.1).card = r - (b - a) := by
 have hs := card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
  fun i : Fin r => i.1 < a ∨ b ≤ i.1
 rw [show (univ.filter fun i : Fin r => ¬ (i.1 < a ∨ b ≤ i.1)) =
   univ.filter fun i : Fin r => a ≤ i.1 ∧ i.1 < b by ext i; simp,
  g3 hb, card_univ, Fintype.card_fin] at hs; omega
private theorem jz {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) (hdr : d < r) :
  ∃ B1 B2 : Finset (Bool × Fin r),
   B1 ∈ (wheelMatroid r hr).bases ∧ B2 ∈ (wheelMatroid r hr).bases ∧ (B1 \ B2).card = d ∧
   deltaPair (wheelMatroid r hr) B1 B2 = 2 ^ (d - 1) ∧
   deltaPair (whirlMatroid r hr) B1 B2 = 2 ^ (d - 1) := by
 let B1 := spokeEdges r
 let R0 := (univ.filter fun i : Fin r => 0 ≤ i.1 ∧ i.1 < d).image (false, ·)
 let S0 := (univ.filter fun i : Fin r => i.1 < 1 ∨ d + 1 ≤ i.1).image (true, ·)
 let B2 := R0 ∪ S0
 have q := kb r hr
 have h6 : R0.card = d := (card_image_of_injective _ fun _ _ h => (mk.inj h).2).trans
  ((g3 hdr.le).trans (Nat.sub_zero d))
 have o : S0.card = r - d := (card_image_of_injective _ fun _ _ h =>
  (mk.inj h).2).trans (by rw [fw (by omega) hdr]; omega)
 have h3 : B2 ∈ (wheelMatroid r hr).bases := (qh r hr B2).mpr ⟨by
     rw [card_union_of_disjoint (disjoint_left.2 fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := mem_image.1 h1; obtain ⟨_, _, h⟩ := mem_image.1 h2
      cases h), h6, o]; omega, k6 none fun
   | none => .refl
   | some j => by
    by_cases hj : j.1 ≤ d
    · suffices ∀ m (hm : m ≤ d), ReflTransGen (gAdj (wheelEnds r) B2) none
         (some ⟨m, by omega⟩) from this j.1 hj
      intro m; induction m with
      | zero =>
        exact fun _ => .single ⟨(true, ⟨0, by omega⟩),
         mem_union_right _ (mem_image_of_mem _ (by simp)), inl rfl⟩
      | succ m ih =>
        exact fun hm => (ih (by omega)).tail ⟨(false, ⟨m, by omega⟩),
         mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, by dsimp only; omega⟩)),
         inl (by simp [wheelEnds, mod_eq_of_lt (by omega : m + 1 < r)])⟩
    · exact .single ⟨(true, j), mem_union_right _ (mem_image_of_mem _
       (mem_filter.2 ⟨mem_univ j, inr (by omega)⟩)), inl rfl⟩⟩
 have hi : B1 ∩ B2 = S0 := by ext ⟨b, j⟩; cases b <;> simp [B1, B2, R0, S0, spokeEdges]
 have h7 : (B1 \ B2).card = d := by
  have := card_sdiff_add_card_inter B1 B2; rw [hi, o, jd] at this; omega
 have h9 : B1 ≠ B2 := fun h => by simp [h] at h7; omega
 have c := (q4 _ q).trans (q4 _ h3).symm; have l : (wheelMatroid r hr).rk (B1 ∪ B2) = r :=
  le_antisymm ((z6 _ _).trans_eq (qa r hr)) (by
   have h := zw (wheelMatroid r hr) (subset_union_left (s₁ := B1) (s₂ := B2))
   rw [(q3 _ B1).mp ⟨_, q, Subset.rfl⟩, q4 _ q, qa] at h; exact h)
 have ha : ((B1 ∪ B2) \ (B1 ∩ B2)).card = 2 * d := by
  rw [card_sdiff_of_subset inter_subset_union]; have h0 := card_union_add_card_inter B1 B2
  rw [hi, o, ← c, jd] at h0; rw [hi, o]; omega
 have h8 : deltaPair (wheelMatroid r hr) B1 B2 = 2 ^ (d - 1) := by
  have hp : 0 < deltaPair (wheelMatroid r hr) B1 B2 := card_pos.2 ⟨s(B1, B2),
   mem_image.2 ⟨(B1, B2), mem_filter.2 ⟨mem_product.2
    ⟨(qb _ _).2 ⟨_, q, Subset.rfl⟩, (qb _ _).2 ⟨_, h3, Subset.rfl⟩⟩,
    c, rfl⟩, rfl⟩⟩
  rw [z5 _ ⟨_, q, Subset.rfl⟩ ⟨_, h3, Subset.rfl⟩ c h9 (l.trans (jd r).symm)] at hp ⊢
  exact (j0 hr hd hdr.le _ _ inter_subset_union
   ⟨_, q, inter_subset_left⟩ (hi.symm ▸ o) ha l fun ⟨h, _⟩ => by
    have : (true, ⟨0, by omega⟩) ∈ rimEdges r := h (hi ▸ mem_image_of_mem _ (by simp))
    simp [rimEdges] at this).resolve_left hp.ne'
 have h5 : deltaPair (whirlMatroid r hr) B1 B2 = deltaPair (wheelMatroid r hr) B1 B2 :=
  cn fun J hb => ⟨fun ⟨B, hB, hJB⟩ => ((q8 r hr B).1 hB).elim (fun hf => by
    subst hf; have hg : J.card ≤ d := h6 ▸ card_le_card fun ⟨b, j⟩ he => by
      cases (mem_filter.1 (hJB he)).2
      simpa [B1, B2, R0, S0, spokeEdges] using hb he
    obtain ⟨z, hz⟩ := zn (s := J) (t := rimEdges r) (by rw [qz]; omega)
    exact ⟨_, rimEdges_circuit_hyperplane r hr z (mem_sdiff.1 hz).1
      (true, ⟨0, by omega⟩) (by simp [rimEdges]), fun w hw => mem_insert_of_mem
       (mem_erase.2 ⟨fun h => (mem_sdiff.1 hz).2 (h ▸ hw), hJB hw⟩)⟩)
   fun hw => ⟨B, hw, hJB⟩, fun ⟨B, hB, hJB⟩ => ⟨B, mem_insert_of_mem hB, hJB⟩⟩
 exact ⟨B1, B2, q, h3, h7, h8, h5.trans h8⟩
private theorem cd {d : ℕ} (hd : 1 ≤ d) : 2 ^ d - 2 + 1 = 2 ^ d - 1 := by
 have : 2 ^ 1 ≤ 2 ^ d := pow_le_pow_right (by omega) hd; omega
private theorem g0 {r d : ℕ} (hr : 3 ≤ r) (hd : 2 ≤ d) (hdr : d ≤ r) :
  ∃ B1 B2 : Finset (Bool × Fin r),
    B1 ∈ (wheelMatroid r hr).bases ∧ B2 ∈ (wheelMatroid r hr).bases ∧ (B1 \ B2).card = d ∧
    deltaPair (wheelMatroid r hr) B1 B2 = (if d = 2 then 2 else 2 ^ d - 2) ∧
    deltaPair (whirlMatroid r hr) B1 B2 = 2 ^ d - 1 := by
 let i0 : Fin r := ⟨0, by omega⟩
 let B1 : Finset (Bool × Fin r) := insert (true, i0)
  ((univ.filter fun i : Fin r => 1 ≤ i.1 ∧ i.1 < r).image (false, ·))
 let S2 := (univ.filter fun i : Fin r => 1 ≤ i.1 ∧ i.1 < d).image (true, ·)
 let R2 := (univ.filter fun i : Fin r => i.1 < 1 ∨ d ≤ i.1).image (false, ·)
 let B2 := S2 ∪ R2
 have h7 : ∀ (B : Finset (Bool × Fin r)) m, 1 ≤ m → m ≤ r →
    (∀ t : Fin r, m ≤ t.1 → (false, t) ∈ B) →
    ∀ j : Fin r, m ≤ j.1 → ReflTransGen (gAdj (wheelEnds r) B) (some i0) (some j) :=
  fun B m hm1 hm hg j hmj => by
    suffices ∀ k, m ≤ r - k → ReflTransGen (gAdj (wheelEnds r) B) (some i0)
        (some ⟨(r - k) % r, mod_lt _ (by omega)⟩) by
      have h0 := this (r - j.1) (by omega)
      rwa [show (⟨(r - (r - j.1)) % r, mod_lt _ (by omega)⟩ : Fin r) = j from
        Fin.ext (by simp [show r - (r - j.1) = j.1 by omega, mod_eq_of_lt j.2])] at h0
    intro k; induction k with
    | zero =>
       exact fun _ => (show (⟨(r - 0) % r, mod_lt _ (by omega)⟩ : Fin r) = i0 from
          Fin.ext (by simp [i0])).symm ▸ .refl
    | succ k ih =>
       exact fun hk => ReflTransGen.tail (ih (by omega))
        ⟨(false, ⟨r - (k + 1), by omega⟩), hg _ (by dsimp only; omega),
         inr (Prod.ext (congrArg some (Fin.ext (mod_eq_of_lt (by omega)).symm))
           (congrArg some (Fin.ext (by
             change (r - (k + 1) + 1) % r = (r - k) % r; congr 1; omega))))⟩
 have q : B1.card = r := by
  rw [card_insert_of_notMem (by simp),
    card_image_of_injective _ fun _ _ h => (mk.inj h).2, g3 le_rfl]; omega
 have l : B1 ∈ (wheelMatroid r hr).bases := (qh r hr B1).mpr ⟨q, k6 none fun
    | none => .refl
    | some j => (ReflTransGen.single ⟨(true, i0), mem_insert_self _ _, inl rfl⟩).trans
        (if hj : j.1 = 0 then (Fin.ext hj : j = i0) ▸ .refl else h7 B1 1 le_rfl (by omega)
          (fun t ht => mem_insert_of_mem (mem_image_of_mem _
            (mem_filter.2 ⟨mem_univ t, ht, t.2⟩))) j (by omega))⟩
 have c : B2.card = r := by
  rw [card_union_of_disjoint (disjoint_left.2 fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := mem_image.1 h1; obtain ⟨_, _, h⟩ := mem_image.1 h2
      cases h), card_image_of_injective _ fun _ _ h => (mk.inj h).2,
    card_image_of_injective _ fun _ _ h => (mk.inj h).2,
    g3 hdr, fw (by omega) hdr]; omega
 have h8 : B2 ∈ (wheelMatroid r hr).bases := (qh r hr B2).mpr ⟨c, k6 none fun
    | none => .refl
    | some j => by
      have h0 : ReflTransGen (gAdj (wheelEnds r) B2) none (some i0) :=
        (ReflTransGen.single ⟨(true, ⟨1, by omega⟩), mem_union_left _
          (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, le_rfl, hd⟩)), inl rfl⟩).tail
          ⟨(false, i0), mem_union_right _ (mem_image_of_mem _ (by simp [i0])),
           inr (by simp [wheelEnds, i0, mod_eq_of_lt (by omega : 1 < r)])⟩
      by_cases hj0 : j.1 = 0; · exact (Fin.ext hj0 : j = i0) ▸ h0
      by_cases h9 : j.1 < d
      · exact .single ⟨(true, j), mem_union_left _ (mem_image_of_mem _
          (mem_filter.2 ⟨mem_univ j, by omega, h9⟩)), inl rfl⟩
      · exact h0.trans (h7 B2 d (by omega) hdr (fun t ht => mem_union_right _
          (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ t, inr ht⟩)))
          j (by omega))⟩
 let K := B1 ∩ B2; let U := B1 ∪ B2
 have ha : K = (univ.filter fun i : Fin r => d ≤ i.1 ∧ i.1 < r).image (false, ·) := by
  ext ⟨b, j⟩; have := j.2; cases b
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨_, h2⟩ := mem_inter.1 h
      have h1' : 1 ≤ j.1 := by
        rcases mem_insert.1 (mem_inter.1 h).1 with h1 | h1
        · exact Bool.noConfusion (mk.inj h1).1
        · obtain ⟨_, ht, he⟩ := mem_image.1 h1
          exact ((mk.inj he).2 ▸ (mem_filter.1 ht).2).1
      rcases mem_union.1 h2 with h2 | h2 <;> obtain ⟨_, ht, he⟩ := mem_image.1 h2
      · exact Bool.noConfusion (mk.inj he).1
      · have h2' := (mk.inj he).2 ▸ (mem_filter.1 ht).2
        exact mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ j, by omega, j.2⟩, rfl⟩
    · obtain ⟨_, hk, he⟩ := mem_image.1 h
      have hj := (mk.inj he).2 ▸ (mem_filter.1 hk).2
      exact mem_inter.2 ⟨mem_insert_of_mem (mem_image_of_mem _
          (mem_filter.2 ⟨mem_univ j, by omega⟩)),
        mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ j, inr hj.1⟩))⟩
  · refine iff_of_false (fun h => ?_) (fun h => by
      obtain ⟨_, _, he⟩ := mem_image.1 h; exact Bool.noConfusion (mk.inj he).1)
    obtain ⟨h1, h2⟩ := mem_inter.1 h; rcases mem_insert.1 h1 with h1 | h1
    · have hj0 : j = i0 := (mk.inj h1).2; subst hj0
      rcases mem_union.1 h2 with h2 | h2 <;>
        obtain ⟨_, hk, he⟩ := mem_image.1 h2
      · have := (mk.inj he).2 ▸ (mem_filter.1 hk).2; dsimp only [i0] at this; omega
      · exact Bool.noConfusion (mk.inj he).1
    · obtain ⟨_, _, he⟩ := mem_image.1 h1; exact Bool.noConfusion (mk.inj he).1
 have h5 : K.card = r - d := by
  rw [ha, card_image_of_injective _ fun _ _ h => (mk.inj h).2, g3 le_rfl]
 have hh : (B1 \ B2).card = d := by
  have := card_sdiff_add_card_inter B1 B2; change _ + K.card = _ at this; omega
 have hi : B1 ≠ B2 := fun h => by simp [h] at hh; omega
 have h6 : K ⊆ rimEdges r := fun e he => by
  rw [ha] at he; obtain ⟨_, _, rfl⟩ := mem_image.1 he; simp [rimEdges]
 have hl : rimEdges r ⊆ U := fun ⟨b, j⟩ hj => by
  cases (mem_filter.1 hj).2
  exact if hj0 : j.1 = 0 then mem_union_right _ (mem_union_right _
    (mem_image_of_mem _ (by simp [hj0])))
  else mem_union_left _ (mem_insert_of_mem
    (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ j, by omega, j.2⟩)))
 have hn : (U \ K).card = 2 * d := by
  rw [card_sdiff_of_subset inter_subset_union]; have h := card_union_add_card_inter B1 B2
  change U.card + K.card = _ at h; rw [q, c, h5] at h; change U.card - K.card = _; omega
 have o : (wheelMatroid r hr).rk U = r := le_antisymm ((z6 _ U).trans_eq (qa r hr)) (by
    have h := zw (wheelMatroid r hr) (subset_union_left (s₁ := B1) (s₂ := B2))
    rwa [(q3 _ B1).mp ⟨_, l, Subset.rfl⟩, q] at h)
 let C : Finset U := univ.filter (·.1 ∈ K)
 let H' : Finset {x : U // x ∉ C} := univ.filter (·.1.1 ∈ rimEdges r)
 have ho : univ \ H' ∈ (((wheelMatroid r hr).restrict U).contract C).bases := by
  rw [ql hr U K inter_subset_union ⟨_, l, inter_subset_left⟩ o]
  let T := (univ.filter fun i : Fin r => 0 ≤ i.1 ∧ i.1 < d).image (true, ·) ∪ K
  rw [show (univ \ H').image (·.1.1) ∪ K = T by
    ext ⟨b, j⟩; cases b; · simp [T, H', rimEdges]
    have hp : (true, j) ∉ K := fun h => by simpa [rimEdges] using h6 h
    have hq : (true, j) ∈ U ↔ j.1 < d := ⟨fun h => by
        rcases mem_union.1 h with h | h
        · rcases mem_insert.1 h with h | h
          · have : j = i0 := (mk.inj h).2; subst this; exact (by omega : 0 < d)
          · obtain ⟨_, _, he⟩ := mem_image.1 h; exact Bool.noConfusion (mk.inj he).1
        · rcases mem_union.1 h with h | h <;> obtain ⟨t, ht, he⟩ := mem_image.1 h
          · exact ((mk.inj he).2 ▸ (mem_filter.1 ht).2).2
          · exact Bool.noConfusion (mk.inj he).1,
       fun h => if h0 : j.1 = 0 then mem_union_left _
          ((show (true, j) = (true, i0) from Prod.ext rfl (Fin.ext h0)) ▸ mem_insert_self _ _)
        else mem_union_right _ (mem_union_left _ (mem_image_of_mem _
          (mem_filter.2 ⟨mem_univ j, by omega, h⟩)))⟩
    simp only [T, mem_union, hp, or_false, mem_image, mem_filter, mem_univ, true_and, zero_le]
    exact ⟨fun ⟨w, _, he⟩ => ⟨j, hq.1 (he ▸ w.1.2), rfl⟩,
      fun ⟨_, ht, he⟩ => ⟨⟨⟨(true, j), hq.2 ((mk.inj he).2 ▸ ht)⟩,
        by simp [C, hp]⟩, by simp [H', rimEdges], rfl⟩⟩,
    qh]
  have hu : T.card = r := by
    rw [card_union_of_disjoint (disjoint_left.2 fun _ h1 h2 => by
        obtain ⟨_, _, rfl⟩ := mem_image.1 h1; simpa [rimEdges] using h6 h2),
      card_image_of_injective _ fun _ _ h => (mk.inj h).2, g3 hdr, h5]
    omega
  refine ⟨hu, k6 none fun
    | none => .refl
    | some j => if h9 : j.1 < d then .single ⟨(true, j), mem_union_left _
        (mem_image_of_mem _ (by simp [h9])), inl rfl⟩
      else (ReflTransGen.single ⟨(true, i0), mem_union_left _ (mem_image_of_mem _
        (mem_filter.2 ⟨mem_univ i0, by dsimp only [i0]; omega⟩)),
        inl rfl⟩).trans (h7 T d (by omega) hdr (fun t ht => mem_union_right _
          (ha ▸ mem_image_of_mem _ (by simp [ht]))) j (by omega))⟩
 have hf := g9 (r - d) r d hr (by omega) hdr rfl U K
  inter_subset_union ⟨_, l, inter_subset_left⟩ h5 hn o h6 hl ho
 rw [if_neg (by omega : d ≠ 1)] at hf
 have h3 : (whirlMatroid r hr).rk U = r := le_antisymm ((z6 _ U).trans_eq (qy r hr)) (by
    have h := zw (whirlMatroid r hr) (subset_union_left (s₁ := B1) (s₂ := B2))
    rwa [(q3 _ B1).mp ⟨_, mem_insert_of_mem l, Subset.rfl⟩, q] at h)
 refine ⟨B1, B2, l, h8, hh, (z5 (wheelMatroid r hr) ⟨_, l, Subset.rfl⟩
    ⟨_, h8, Subset.rfl⟩ (q.trans c.symm) hi (o.trans q.symm)).trans hf, ?_⟩
 have hb := ga hr (by omega) hdr U K inter_subset_union ⟨_, l, inter_subset_left⟩ h5 hn o h6 hl
 dsimp only at hb; rw [if_pos ho, hf] at hb; have hv := z5 (whirlMatroid r hr)
  ⟨_, mem_insert_of_mem l, Subset.rfl⟩
  ⟨_, mem_insert_of_mem h8, Subset.rfl⟩
  (q.trans c.symm) hi (h3.trans q.symm)
 refine hv.trans (hb.trans ?_)
 split_ifs with hd2; · subst hd2; rfl
 exact cd (by omega)

/-- Complete resolution of Question 6.4 of Ramirez Alfonsin and Stamate (`arXiv:2611.39094`):
for every `r ≥ 3` and `1 ≤ d ≤ r`, the exact set of values `Δ^{M(W_r)}_{B₁, B₂}` over basis pairs
`B₁, B₂` of the wheel matroid `M(W_r)` with `|B₁ \ B₂| = d` is `{2^(d - 1)}` for `d ∈ {1, 2}`,
`{2^(d - 1), 2^d - 2}` for `3 ≤ d < r`, and `{2^r - 2}` for `d = r`. -/
theorem wheel_delta_spectrum {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) (hdr : d ≤ r) (m : ℕ) :
    (∃ B₁ ∈ (wheelMatroid r hr).bases, ∃ B₂ ∈ (wheelMatroid r hr).bases,
      (B₁ \ B₂).card = d ∧ deltaPair (wheelMatroid r hr) B₁ B₂ = m) ↔
    (if d ≤ 2 then m = 2 ^ (d - 1)
     else if d < r then m = 2 ^ (d - 1) ∨ m = 2 ^ d - 2
     else m = 2 ^ r - 2) := by
 constructor
 · rintro ⟨B₁, hB1, B₂, hB2, hdiff, rfl⟩
   have c : B₁.card = r := (q4 _ hB1).trans (qa r hr)
   have h0 : B₂.card = r := (q4 _ hB2).trans (qa r hr)
   have h5 : B₁ ≠ B₂ := fun h => by simp [h] at hdiff; omega
   have hpos : 0 < deltaPair (wheelMatroid r hr) B₁ B₂ := card_pos.2
     ⟨s(B₁, B₂), mem_image.2 ⟨(B₁, B₂), mem_filter.2
       ⟨mem_product.2 ⟨(qb _ _).2 ⟨_, hB1, Subset.refl _⟩,
         (qb _ _).2 ⟨_, hB2, Subset.refl _⟩⟩, c.trans h0.symm, rfl⟩, rfl⟩⟩
   have q : (wheelMatroid r hr).rk (B₁ ∪ B₂) = r := by
        have h1 := z6 (wheelMatroid r hr) (B₁ ∪ B₂); rw [qa] at h1
        have h2 := zw (wheelMatroid r hr) (subset_union_left (s₁ := B₁) (s₂ := B₂))
        rw [(q3 _ B₁).mp ⟨B₁, hB1, Subset.rfl⟩, c] at h2; omega
   by_cases o : d = r
   · subst d
     rw [if_neg (by omega), if_neg (by omega), k8 _ hB1 hB2 (by rw [qe, qa])
         (by rwa [qa]) (by rw [qa]; omega),
       wheel_bcCount r hr]
   · rw [z5 _ ⟨_, hB1, Subset.refl _⟩
       ⟨_, hB2, Subset.refl _⟩ (c.trans h0.symm) h5 (q.trans c.symm)] at hpos ⊢
     have h3 : (B₁ ∩ B₂).card = r - d := by
       have := card_sdiff_add_card_inter B₁ B₂; omega
     have t : ((B₁ ∪ B₂) \ (B₁ ∩ B₂)).card = 2 * d := by
       rw [card_sdiff_of_subset (inter_subset_left.trans subset_union_left)]
       have := card_union_add_card_inter B₁ B₂; omega
     by_cases w : B₁ ∩ B₂ ⊆ rimEdges r ∧ rimEdges r ⊆ B₁ ∪ B₂
     · have hf := fb hr hd hdr (B₁ ∪ B₂) (B₁ ∩ B₂) (inter_subset_left.trans subset_union_left)
         ⟨_, hB1, inter_subset_left⟩ h3 t q w.1 w.2
       dsimp only at hf; split_ifs at hf with hSb hd1 hd2
       · omega
       · rw [hf, hd2]; norm_num
       · rw [if_neg (by omega), if_pos (by omega)]; exact inr hf
       · have hv := hf.resolve_left (Nat.ne_of_gt hpos)
         by_cases hle2 : d ≤ 2
         · rw [if_pos hle2]; exact hv
         · rw [if_neg hle2, if_pos (by omega)]; exact inl hv
     · have hv := (j0 hr hd hdr (B₁ ∪ B₂) (B₁ ∩ B₂) (inter_subset_left.trans subset_union_left)
         ⟨_, hB1, inter_subset_left⟩ h3 t q w).resolve_left (Nat.ne_of_gt hpos)
       by_cases hle2 : d ≤ 2
       · rw [if_pos hle2]; exact hv
       · rw [if_neg hle2, if_pos (by omega)]; exact inl hv
 · split_ifs with hle2 hlt
   · rintro rfl
     obtain ⟨B₁, B₂, h1, h2, hd', hw, _⟩ := jz hr hd (by omega)
     exact ⟨B₁, h1, B₂, h2, hd', hw⟩
   · rintro (rfl | rfl)
     · obtain ⟨B₁, B₂, h1, h2, hd', hw, _⟩ := jz hr hd hlt
       exact ⟨B₁, h1, B₂, h2, hd', hw⟩
     · obtain ⟨B₁, B₂, h1, h2, hd', hw, _⟩ := g0 hr (by omega) hdr
       rw [if_neg (by omega)] at hw; exact ⟨B₁, h1, B₂, h2, hd', hw⟩
   · rintro rfl
     have l : d = r := by omega
     subst l; obtain ⟨B₁, B₂, h1, h2, hd', hw, _⟩ := g0 hr (by omega) le_rfl
     rw [if_neg (by omega)] at hw; exact ⟨B₁, h1, B₂, h2, hd', hw⟩

/-- Complete resolution of Question 6.5 of Ramirez Alfonsin and Stamate (`arXiv:2611.39094`):
for every `r ≥ 3` and `1 ≤ d ≤ r`, the exact set of values `Δ^{𝒲_r}_{B₁, B₂}` over basis pairs
`B₁, B₂` of the rank-`r` whirl `𝒲_r` with `|B₁ \ B₂| = d` is `{1}` for `d = 1`,
`{2^(d - 1), 2^d - 1}` for `2 ≤ d < r`, and `{2^r - 1}` for `d = r`. -/
theorem whirl_delta_spectrum {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) (hdr : d ≤ r) (m : ℕ) :
    (∃ B₁ ∈ (whirlMatroid r hr).bases, ∃ B₂ ∈ (whirlMatroid r hr).bases,
      (B₁ \ B₂).card = d ∧ deltaPair (whirlMatroid r hr) B₁ B₂ = m) ↔
    (if d = 1 then m = 1
     else if d < r then m = 2 ^ (d - 1) ∨ m = 2 ^ d - 1
     else m = 2 ^ r - 1) := by
 constructor
 · rintro ⟨B₁, hB1, B₂, hB2, hdiff, rfl⟩
   have o : B₁.card = r := (q4 _ hB1).trans (qy r hr)
   have h3 : B₂.card = r := (q4 _ hB2).trans (qy r hr)
   have h9 : B₁ ≠ B₂ := fun h => by simp [h] at hdiff; omega
   have hpos : 0 < deltaPair (whirlMatroid r hr) B₁ B₂ := card_pos.2
     ⟨s(B₁, B₂), mem_image.2 ⟨(B₁, B₂), mem_filter.2
       ⟨mem_product.2 ⟨(qb _ _).2 ⟨_, hB1, Subset.refl _⟩,
         (qb _ _).2 ⟨_, hB2, Subset.refl _⟩⟩, o.trans h3.symm, rfl⟩, rfl⟩⟩
   have l : (whirlMatroid r hr).rk (B₁ ∪ B₂) = r := by
        have h1 := z6 (whirlMatroid r hr) (B₁ ∪ B₂); rw [qy] at h1
        have h2 := zw (whirlMatroid r hr) (subset_union_left (s₁ := B₁) (s₂ := B₂))
        rw [(q3 _ B₁).mp ⟨B₁, hB1, Subset.rfl⟩, o] at h2; omega
   by_cases h5 : d = r
   · subst d
     rw [if_neg (by omega), if_neg (by omega), k8 _ hB1 hB2 (by rw [qe, qy])
         (by rwa [qy]) (by rw [qy]; omega),
       whirl_bcCount r hr]
   · let U := B₁ ∪ B₂; let K := B₁ ∩ B₂
     have h6 : K.card = r - d := by
       have hn : (B₁ \ B₂).card + K.card = B₁.card := card_sdiff_add_card_inter B₁ B₂; omega
     have c : (U \ K).card = 2 * d := by
       rw [card_sdiff_of_subset (inter_subset_left.trans subset_union_left)]
       have ho : U.card + K.card = B₁.card + B₂.card := card_union_add_card_inter B₁ B₂
       change U.card - K.card = 2 * d; omega
     have h0 : (wheelMatroid r hr).IsIndep K := by
       rcases (q8 r hr B₁).mp hB1 with rfl | hw
       · obtain ⟨e, he⟩ := card_pos.1 (by rw [hdiff]; omega)
         exact ⟨_, rimEdges_circuit_hyperplane r hr e (mem_sdiff.1 he).1
           (true, ⟨0, by omega⟩) (by simp [rimEdges]), fun z hz => mem_insert_of_mem
             (mem_erase.2 ⟨fun h => (mem_sdiff.1 he).2
              (h ▸ (mem_inter.1 hz).2), (mem_inter.1 hz).1⟩)⟩
       · exact ⟨B₁, hw, inter_subset_left⟩
     have q : (wheelMatroid r hr).rk U = r :=
       le_antisymm ((z6 (wheelMatroid r hr) U).trans_eq (qa r hr)) (by
         rcases (q8 r hr B₁).mp hB1 with rfl | hw
         · have hj : B₂ ∈ (wheelMatroid r hr).bases :=
             ((q8 r hr B₂).mp hB2).resolve_left fun h => h9 h.symm
           have hm := zw (wheelMatroid r hr) (subset_union_right (s₁ := rimEdges r) (s₂ := B₂))
           rwa [(q3 _ B₂).mp ⟨_, hj, Subset.rfl⟩, h3] at hm
         · have hm := zw (wheelMatroid r hr) (subset_union_left (s₁ := B₁) (s₂ := B₂))
           rwa [(q3 _ B₁).mp ⟨_, hw, Subset.rfl⟩, o] at hm)
     have ha := z5 _ (I₁ := B₁) (I₂ := B₂) ⟨_, hB1, Subset.rfl⟩ ⟨_, hB2, Subset.rfl⟩
       (o.trans h3.symm) h9 (l.trans o.symm)
     dsimp only at ha; rw [ha] at hpos ⊢; by_cases hfull : K ⊆ rimEdges r ∧ rimEdges r ⊆ U
     · have hb : K ⊆ U := inter_subset_left.trans subset_union_left
       have hg := ga hr hd hdr U K hb h0 h6 c q hfull.1 hfull.2
       have hf := fb hr hd hdr U K hb h0 h6 c q hfull.1 hfull.2
       dsimp only at hg hf hpos ⊢; rw [hg] at hpos ⊢
       by_cases hh : univ \ (univ.filter fun x : {x : U // x ∉
           univ.filter fun z : U => z.1 ∈ K} => x.1.1 ∈ rimEdges r) ∈
           (((wheelMatroid r hr).restrict U).contract (univ.filter fun z : U => z.1 ∈ K)).bases
       · rw [if_pos hh] at hf ⊢; rw [hf]
         by_cases hd1 : d = 1
         · subst hd1; rfl
         · rw [if_neg hd1, if_pos (by omega)]; right
           split_ifs with hd2
           · subst hd2; rfl
           · exact cd hd
       · rw [if_neg hh] at hf hpos ⊢
         have hv := hf.resolve_left (Nat.ne_of_gt hpos); by_cases hd1 : d = 1
         · subst hd1; exact hv
         · rw [if_neg hd1, if_pos (by omega)]; exact inl hv
     · let C : Finset U := univ.filter fun z : U => z.1 ∈ K
       have t : C.image Subtype.val = K := by
         ext e; simp only [C, mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
         exact ⟨fun ⟨_, _, h, rfl⟩ => h, fun h =>
           ⟨e, inter_subset_left.trans subset_union_left h, h, rfl⟩⟩
       have hi : ((whirlMatroid r hr).restrict U).IsIndep C := by
         rw [k4, t]; exact ⟨_, hB1, inter_subset_left⟩
       have h7 : (((whirlMatroid r hr).restrict U).contract C).bases =
           (((wheelMatroid r hr).restrict U).contract C).bases := by
         ext A; have h1 := q6 (whirlMatroid r hr) (A.image (fun x => x.1.1) ∪ K)
         rw [qy r hr] at h1; rw [z7 _ Subset.rfl hi ((q3 _ C).1 hi).symm, qk, image_union, t, l,
           show (A.image Subtype.val).image Subtype.val = A.image (fun x => x.1.1) from image_image,
           ← card_image_of_injective (A.image Subtype.val ∪ C) Subtype.val_injective,
           image_union,
           show (A.image Subtype.val).image Subtype.val = A.image (fun x => x.1.1) from image_image,
           t, ← h1, q8, ql hr U K (inter_subset_left.trans subset_union_left) h0 q]
         exact ⟨fun h => h.resolve_left fun hr' => hfull ⟨hr' ▸ subset_union_right,
           hr' ▸ union_subset (fun z hz => by
             obtain ⟨w, _, rfl⟩ := mem_image.1 hz; exact w.1.2)
             (inter_subset_left.trans subset_union_left)⟩, inr⟩
       have hl : (((whirlMatroid r hr).restrict U).contract C).bcCount =
           (((wheelMatroid r hr).restrict U).contract C).bcCount := by
         unfold FinMatroid.bcCount FinMatroid.baseCobase; rw [h7]
       rw [hl] at hpos ⊢; have hv := (j0 hr hd hdr U K
         (inter_subset_left.trans subset_union_left) h0 h6 c q
         hfull).resolve_left (Nat.ne_of_gt hpos)
       by_cases hd1 : d = 1
       · subst hd1; exact hv
       · rw [if_neg hd1, if_pos (by omega)]; exact inl hv
 · split_ifs with hd1 hlt
   · subst hd1; rintro rfl
     obtain ⟨B₁, B₂, h1, h2, hd', _, hwh⟩ := jz hr le_rfl (by omega)
     exact ⟨B₁, mem_insert_of_mem h1, B₂, mem_insert_of_mem h2, hd', hwh⟩
   · rintro (rfl | rfl)
     · obtain ⟨B₁, B₂, h1, h2, hd', _, hwh⟩ := jz hr hd hlt
       exact ⟨B₁, (q8 r hr B₁).mpr (inr h1), B₂, (q8 r hr B₂).mpr (inr h2), hd', hwh⟩
     · obtain ⟨B₁, B₂, h1, h2, hd', _, hwh⟩ := g0 hr (by omega) hdr
       exact ⟨B₁, (q8 r hr B₁).mpr (inr h1), B₂, (q8 r hr B₂).mpr (inr h2), hd', hwh⟩
   · have h8 : d = r := by omega
     subst h8; rintro rfl; obtain ⟨B₁, B₂, h1, h2, hd', _, hwh⟩ := g0 hr (by omega) le_rfl
     exact ⟨B₁, (q8 d hr B₁).mpr (inr h1), B₂, (q8 d hr B₂).mpr (inr h2), hd', hwh⟩

/-- Negative answer to Question 6.4 of Ramirez Alfonsin and Stamate (`arXiv:2611.39094`) as
printed: for every `r ≥ 4` and every `2 < d < r`, there exist bases `B₁, B₂` of `M(W_r)` with
`|B₁ \ B₂| = d` (attaining `2^(d - 1)` and `2^d - 2`), and no basis pair with `|B₁ \ B₂| = d`
satisfies the queried condition `Δ^{M(W_r)}_{B₁, B₂} ∈ {2^(d - 2), 2^(d - 1) - 2}`. -/
theorem wheel_question_6_4_refuted {r d : ℕ} (hr : 4 ≤ r) (hd : 2 < d) (hdr : d < r) :
    (∃ B₁ ∈ (wheelMatroid r (Nat.le_of_succ_le hr)).bases,
      ∃ B₂ ∈ (wheelMatroid r (Nat.le_of_succ_le hr)).bases,
      (B₁ \ B₂).card = d) ∧
    ∀ B₁ ∈ (wheelMatroid r (Nat.le_of_succ_le hr)).bases,
      ∀ B₂ ∈ (wheelMatroid r (Nat.le_of_succ_le hr)).bases,
      (B₁ \ B₂).card = d →
      deltaPair (wheelMatroid r (Nat.le_of_succ_le hr)) B₁ B₂ ≠ 2 ^ (d - 2) ∧
      deltaPair (wheelMatroid r (Nat.le_of_succ_le hr)) B₁ B₂ ≠ 2 ^ (d - 1) - 2 := by
 have q : 2 ≤ 2 ^ (d - 2) :=
   le_trans (by norm_num : 2 ≤ 2 ^ 1) (pow_le_pow_right (by omega) (by omega))
 have t : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
   calc
    2 ^ (d - 1) = 2 ^ ((d - 2) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (d - 2) := by rw [pow_succ']
 have c : 2 ^ d = 4 * 2 ^ (d - 2) := by
   calc
    2 ^ d = 2 ^ ((d - 2) + 2) := by congr 1; omega
    _ = 4 * 2 ^ (d - 2) := by rw [pow_add]; ring
 refine ⟨?_, fun B₁ h1 B₂ h2 w => ?_⟩
 · obtain ⟨B₁, h1, B₂, h2, w, _⟩ :=
    (wheel_delta_spectrum (r := r) (d := d) (by omega) (by omega) (by omega) (2 ^ d - 2)).2
     (by rw [if_neg (by omega), if_pos hdr]; exact inr rfl)
   exact ⟨B₁, h1, B₂, h2, w⟩
 · have hm := (wheel_delta_spectrum (r := r) (d := d) (by omega) (by omega) (by omega) _).1
    ⟨B₁, h1, B₂, h2, w, rfl⟩
   rw [if_neg (by omega), if_pos hdr] at hm; omega

/-- Negative answer to Question 6.5 of Ramirez Alfonsin and Stamate (`arXiv:2611.39094`) as
printed: for every `r ≥ 3` and every `1 < d < r`, there exist bases `B₁, B₂` of `𝒲_r` with
`|B₁ \ B₂| = d` (attaining `2^(d - 1)` and `2^d - 1`), and no basis pair with `|B₁ \ B₂| = d`
satisfies the queried condition `Δ^{𝒲_r}_{B₁, B₂} ∈ {2^(d - 2), 2^(d - 1) - 1}`. -/
theorem whirl_question_6_5_refuted {r d : ℕ} (hr : 3 ≤ r) (hd : 1 < d) (hdr : d < r) :
    (∃ B₁ ∈ (whirlMatroid r hr).bases, ∃ B₂ ∈ (whirlMatroid r hr).bases,
      (B₁ \ B₂).card = d) ∧
    ∀ B₁ ∈ (whirlMatroid r hr).bases, ∀ B₂ ∈ (whirlMatroid r hr).bases,
      (B₁ \ B₂).card = d →
      deltaPair (whirlMatroid r hr) B₁ B₂ ≠ 2 ^ (d - 2) ∧
      deltaPair (whirlMatroid r hr) B₁ B₂ ≠ 2 ^ (d - 1) - 1 := by
 have q : 1 ≤ 2 ^ (d - 2) := one_le_two_pow; have t : 2 ^ (d - 1) = 2 * 2 ^ (d - 2) := by
   calc
    2 ^ (d - 1) = 2 ^ ((d - 2) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (d - 2) := by rw [pow_succ']
 have c : 2 ^ d = 4 * 2 ^ (d - 2) := by
   calc
    2 ^ d = 2 ^ ((d - 2) + 2) := by congr 1; omega
    _ = 4 * 2 ^ (d - 2) := by rw [pow_add]; ring
 refine ⟨?_, fun B₁ h1 B₂ h2 w => ?_⟩
 · obtain ⟨B₁, h1, B₂, h2, w, _⟩ :=
    (whirl_delta_spectrum (r := r) (d := d) hr (by omega) (by omega) (2 ^ d - 1)).2
     (by rw [if_neg (by omega), if_pos hdr]; exact inr rfl)
   exact ⟨B₁, h1, B₂, h2, w⟩
 · have hm := (whirl_delta_spectrum (r := r) (d := d) hr (by omega) (by omega) _).1
    ⟨B₁, h1, B₂, h2, w, rfl⟩
   rw [if_neg (by omega), if_pos hdr] at hm; omega

end Arxiv261139094

end
