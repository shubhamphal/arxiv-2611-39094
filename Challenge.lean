module

public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace Arxiv261139094

structure FinMatroid (E : Type*) [DecidableEq E] [Fintype E] where
  /-- The family of bases of the matroid. -/
  bases : Finset (Finset E)
  /-- The matroid possesses at least one basis. -/
  nonempty : bases.Nonempty
  /-- Basis exchange: for bases `B₁, B₂` and `x ∈ B₁ \ B₂`, some `y ∈ B₂ \ B₁` yields a basis
  `insert y (B₁.erase x)`. -/
  exchange : ∀ ⦃B₁ B₂ : Finset E⦄, B₁ ∈ bases → B₂ ∈ bases →
    ∀ ⦃x : E⦄, x ∈ B₁ \ B₂ → ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ bases

def FinMatroid.IsIndep {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (I : Finset E) : Prop :=
  ∃ B ∈ M.bases, I ⊆ B

def FinMatroid.indepFinset {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Finset (Finset E) :=
  M.bases.biUnion Finset.powerset

def FinMatroid.rank {E : Type*} [DecidableEq E] [Fintype E] (M : FinMatroid E) : ℕ :=
  M.bases.sup Finset.card

def FinMatroid.rk {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (S : Finset E) : ℕ :=
  (M.indepFinset.filter (fun I => I ⊆ S)).sup Finset.card

def FinMatroid.IsCircuit {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (C : Finset E) : Prop :=
  ¬ M.IsIndep C ∧ ∀ x ∈ C, M.IsIndep (C.erase x)

def FinMatroid.dualBases {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Finset (Finset E) :=
  M.bases.image (fun B => Finset.univ \ B)

theorem dualBases_nonempty {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : M.dualBases.Nonempty := sorry

theorem dualBases_exchange {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) ⦃B₁ B₂ : Finset E⦄ (hB₁ : B₁ ∈ M.dualBases) (hB₂ : B₂ ∈ M.dualBases)
    ⦃x : E⦄ (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ M.dualBases := sorry

def FinMatroid.dual {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : FinMatroid E where
  bases := M.dualBases
  nonempty := dualBases_nonempty M
  exchange := dualBases_exchange M

def FinMatroid.IsCocircuit {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (C : Finset E) : Prop :=
  M.dual.IsCircuit C

def FinMatroid.IsSimple {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Prop :=
  ∀ C : Finset E, M.IsCircuit C → 3 ≤ C.card

def FinMatroid.IsCosimple {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Prop :=
  ∀ C : Finset E, M.IsCocircuit C → 3 ≤ C.card

def FinMatroid.HasGirthFour {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Prop :=
  ∀ C : Finset E, M.IsCircuit C → 4 ≤ C.card

def FinMatroid.HasCogirthFour {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Prop :=
  ∀ C : Finset E, M.IsCocircuit C → 4 ≤ C.card

def IsMatroidIso {E₁ E₂ : Type*} [DecidableEq E₁] [Fintype E₁] [DecidableEq E₂] [Fintype E₂]
    (M₁ : FinMatroid E₁) (M₂ : FinMatroid E₂) : Prop :=
  ∃ φ : E₁ ≃ E₂, ∀ B : Finset E₁, B ∈ M₁.bases ↔ B.map φ.toEmbedding ∈ M₂.bases

def FinMatroid.baseCobase {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : Finset (Finset E) :=
  M.bases.filter (fun B => Finset.univ \ B ∈ M.bases)

def FinMatroid.bcCount {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) : ℕ :=
  (M.baseCobase.image (fun B => s(B, Finset.univ \ B))).card

def deltaPair {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (I₁ I₂ : Finset E) : ℕ :=
  (((M.indepFinset ×ˢ M.indepFinset).filter (fun p =>
    p.1.card = p.2.card ∧ p.1.val + p.2.val = I₁.val + I₂.val)).image
      (fun p => s(p.1, p.2))).card

def FinMatroid.cdMinorCount {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (x y : E) : ℕ :=
  let rem := (Finset.univ.erase x).erase y
  (((rem.powerset.filter (fun A =>
    insert x A ∈ M.bases ∧ insert x (rem \ A) ∈ M.bases)).image
      (fun A => s(A, rem \ A)))).card

def FinMatroid.restrictBases {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (S : Finset E) : Finset (Finset {x : E // x ∈ S}) :=
  Finset.univ.powerset.filter (fun B : Finset {x : E // x ∈ S} =>
    B.image Subtype.val ∈ M.indepFinset ∧ B.card = M.rk S)

theorem restrictBases_nonempty {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (S : Finset E) : (M.restrictBases S).Nonempty := sorry

theorem restrictBases_exchange {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (S : Finset E) ⦃B₁ B₂ : Finset {x : E // x ∈ S}⦄
    (hB₁ : B₁ ∈ M.restrictBases S) (hB₂ : B₂ ∈ M.restrictBases S)
    ⦃x : {x : E // x ∈ S}⦄ (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ M.restrictBases S := sorry

def FinMatroid.restrict {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (S : Finset E) : FinMatroid {x : E // x ∈ S} where
  bases := M.restrictBases S
  nonempty := restrictBases_nonempty M S
  exchange := restrictBases_exchange M S

theorem mapEquiv_exchange {E₁ E₂ : Type*} [DecidableEq E₁] [Fintype E₁]
    [DecidableEq E₂] (M : FinMatroid E₁) (φ : E₁ ≃ E₂)
    ⦃B₁ B₂ : Finset E₂⦄
    (hB₁ : B₁ ∈ M.bases.image (fun B => B.map φ.toEmbedding))
    (hB₂ : B₂ ∈ M.bases.image (fun B => B.map φ.toEmbedding))
    ⦃x : E₂⦄ (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ M.bases.image (fun B => B.map φ.toEmbedding) := sorry

def FinMatroid.mapEquiv {E₁ E₂ : Type*} [DecidableEq E₁] [Fintype E₁]
    [DecidableEq E₂] [Fintype E₂] (M : FinMatroid E₁) (φ : E₁ ≃ E₂) : FinMatroid E₂ where
  bases := M.bases.image (fun B => B.map φ.toEmbedding)
  nonempty := M.nonempty.image _
  exchange := mapEquiv_exchange M φ

def FinMatroid.delete {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (D : Finset E) : FinMatroid {x : E // x ∉ D} :=
  (M.restrict (Finset.univ \ D)).mapEquiv
    (Equiv.subtypeEquivRight (fun x : E =>
      Finset.mem_sdiff.trans (and_iff_right (Finset.mem_univ x))))

def FinMatroid.contract {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (C : Finset E) : FinMatroid {x : E // x ∉ C} :=
  (M.dual.delete C).dual

def FinMatroid.cdMinor {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (x y : E) : FinMatroid {z : E // z ≠ x ∧ z ≠ y} :=
  ((M.contract {x}).restrict (Finset.univ.filter (fun z => z.1 ≠ y))).mapEquiv
    { toFun := fun z => ⟨z.1.1, Finset.notMem_singleton.mp z.1.2, (Finset.mem_filter.mp z.2).2⟩
      invFun := fun z => ⟨⟨z.1, Finset.notMem_singleton.mpr z.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2.2⟩⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }

def FinMatroid.HasMinor {E F : Type*} [DecidableEq E] [Fintype E] [DecidableEq F] [Fintype F]
    (M : FinMatroid E) (N : FinMatroid F) : Prop :=
  ∃ (S : Finset E) (C : Finset {x : E // x ∈ S}), IsMatroidIso ((M.restrict S).contract C) N

theorem bcCount_sq_ge_four_mul_minor {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (hr : 2 ≤ M.rank) (hE : Fintype.card E = 2 * M.rank)
    {x y : E} (hxy : x ≠ y) :
    4 * M.cdMinorCount x y * M.cdMinorCount y x ≤ M.bcCount ^ 2 := sorry

theorem bcCount_ge_two_pow {E : Type} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (hr : 1 ≤ M.rank) (hpos : 0 < M.bcCount) :
    2 ^ (M.rank - 1) ≤ M.bcCount := sorry

def gAdj {V E : Type*} (ends : E → V × V) (B : Finset E) (a b : V) : Prop :=
  ∃ e ∈ B, ends e = (a, b) ∨ ends e = (b, a)

def gConn {V E : Type*} (ends : E → V × V) (B : Finset E) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (gAdj ends B) u v

noncomputable def graphicBases {V E : Type*} [Fintype V] [DecidableEq E] [Fintype E]
    (ends : E → V × V) : Finset (Finset E) :=
  @Finset.filter (Finset E) (fun B => B.card + 1 = Fintype.card V ∧ gConn ends B)
    (fun _ => Classical.dec _) Finset.univ.powerset

theorem graphicBases_nonempty {V E : Type*} [Fintype V] [DecidableEq E] [Fintype E]
    [Nonempty V] (ends : E → V × V) (hc : gConn ends Finset.univ) :
    (graphicBases ends).Nonempty := sorry

theorem graphicBases_exchange {V E : Type*} [Fintype V] [DecidableEq E] [Fintype E]
    [Nonempty V] (ends : E → V × V)
    ⦃B₁ B₂ : Finset E⦄ (hB₁ : B₁ ∈ graphicBases ends) (hB₂ : B₂ ∈ graphicBases ends)
    ⦃x : E⦄ (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ graphicBases ends := sorry

noncomputable def graphicMatroid {V E : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq E] [Fintype E] [Nonempty V]
    (ends : E → V × V) (hc : gConn ends Finset.univ) : FinMatroid E where
  bases := graphicBases ends
  nonempty := graphicBases_nonempty ends hc
  exchange := graphicBases_exchange ends

theorem relax_exchange {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (H : Finset E)
    (hcard : H.card = M.rank)
    (hch : ∀ x ∈ H, ∀ y ∉ H, insert y (H.erase x) ∈ M.bases)
    ⦃B₁ B₂ : Finset E⦄ (hB₁ : B₁ ∈ insert H M.bases) (hB₂ : B₂ ∈ insert H M.bases)
    ⦃x : E⦄ (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ insert H M.bases := sorry

def relaxMatroid {E : Type*} [DecidableEq E] [Fintype E]
    (M : FinMatroid E) (H : Finset E) (hcard : H.card = M.rank)
    (hch : ∀ x ∈ H, ∀ y ∉ H, insert y (H.erase x) ∈ M.bases) : FinMatroid E where
  bases := insert H M.bases
  nonempty := ⟨H, Finset.mem_insert_self H M.bases⟩
  exchange := relax_exchange M H hcard hch

theorem uniformBases_exchange (r n : ℕ)
    ⦃B₁ B₂ : Finset (Fin n)⦄ (hB₁ : B₁ ∈ Finset.univ.powersetCard r)
    (hB₂ : B₂ ∈ Finset.univ.powersetCard r) ⦃x : Fin n⦄ (hx : x ∈ B₁ \ B₂) :
    ∃ y ∈ B₂ \ B₁, insert y (B₁.erase x) ∈ Finset.univ.powersetCard r := sorry

def uniformMatroid (r n : ℕ) (hr : r ≤ n) : FinMatroid (Fin n) where
  bases := Finset.univ.powersetCard r
  nonempty := Finset.powersetCard_nonempty.mpr ((Finset.card_univ.trans (Fintype.card_fin
    n)).symm ▸ hr)
  exchange := uniformBases_exchange r n

def wheelEnds (r : ℕ) : Bool × Fin r → Option (Fin r) × Option (Fin r)
  | (false, i) =>
    (some i, some ⟨(i.1 + 1) % r, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => Fin.elim0 (h ▸ i)))⟩)
  | (true, i) => (none, some i)

def rimEdges (r : ℕ) : Finset (Bool × Fin r) :=
  Finset.univ.filter (fun e => e.1 = false)

def spokeEdges (r : ℕ) : Finset (Bool × Fin r) :=
  Finset.univ.filter (fun e => e.1 = true)

theorem wheelEnds_conn (r : ℕ) : gConn (wheelEnds r) Finset.univ := sorry

noncomputable def wheelMatroid (r : ℕ) (_hr : 3 ≤ r) : FinMatroid (Bool × Fin r) :=
  graphicMatroid (wheelEnds r) (wheelEnds_conn r)

theorem rimEdges_card_eq_wheel_rank (r : ℕ) (hr : 3 ≤ r) :
    (rimEdges r).card = (wheelMatroid r hr).rank := sorry

theorem rimEdges_circuit_hyperplane (r : ℕ) (hr : 3 ≤ r) :
    ∀ x ∈ rimEdges r, ∀ y ∉ rimEdges r,
      insert y ((rimEdges r).erase x) ∈ (wheelMatroid r hr).bases := sorry

noncomputable def whirlMatroid (r : ℕ) (hr : 3 ≤ r) : FinMatroid (Bool × Fin r) :=
  relaxMatroid (wheelMatroid r hr) (rimEdges r)
    (rimEdges_card_eq_wheel_rank r hr) (rimEdges_circuit_hyperplane r hr)

theorem wheel_bcCount (r : ℕ) (hr : 3 ≤ r) : (wheelMatroid r hr).bcCount = 2 ^ r - 2 := sorry

theorem whirl_bcCount (r : ℕ) (hr : 3 ≤ r) : (whirlMatroid r hr).bcCount = 2 ^ r - 1 := sorry

theorem simple_cosimple_sub_two_pow_rigidity {r : ℕ} (hr : 3 ≤ r)
    {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E)
    (hMr : M.rank = r) (hE : Fintype.card E = 2 * r) (hpos : 0 < M.bcCount)
    (hs : M.IsSimple) (hcs : M.IsCosimple) :
    2 ^ r - 2 ≤ M.bcCount ∧
    (M.bcCount = 2 ^ r - 2 ↔ IsMatroidIso M (wheelMatroid r hr)) ∧
    (M.bcCount = 2 ^ r - 1 ↔ IsMatroidIso M (whirlMatroid r hr)) := sorry

theorem simple_or_cosimple_bcCount_ge {r : ℕ} (hr : 2 ≤ r)
    {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E)
    (hMr : M.rank = r) (hE : Fintype.card E = 2 * r) (hpos : 0 < M.bcCount)
    (hor : M.IsSimple ∨ M.IsCosimple) :
    3 * 2 ^ (r - 2) ≤ M.bcCount := sorry

theorem whirl_uniqueness_conjecture {r : ℕ} (hr : 3 ≤ r)
    {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E)
    (hMr : M.rank = r) (hE : Fintype.card E = 2 * r) :
    (∃ B₁ ∈ M.bases, ∃ B₂ ∈ M.bases,
      (B₁ \ B₂).card = r ∧ deltaPair M B₁ B₂ = 2 ^ r - 1) ↔
    IsMatroidIso M (whirlMatroid r hr) := sorry

theorem dyadic_sub_two_pow_quantization :
    ∀ (r : ℕ), 1 ≤ r → ∀ {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E),
      M.rank = r → 0 < M.bcCount → M.bcCount < 2 ^ r →
      ∃ k : ℕ, k < r ∧ M.bcCount = 2 ^ r - 2 ^ k := sorry

theorem dyadic_sub_two_pow_attained (r k : ℕ) (hk : k < r) :
    ∃ (E : Type) (_ : DecidableEq E) (_ : Fintype E) (M : FinMatroid E),
      M.rank = r ∧ Fintype.card E = 2 * r ∧ M.bcCount = 2 ^ r - 2 ^ k := sorry

theorem bcCount_eq_two_pow_sub_two_iff {r : ℕ} (hr : 3 ≤ r)
    {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E)
    (hMr : M.rank = r) (hE : Fintype.card E = 2 * r) :
    M.bcCount = 2 ^ r - 2 ↔
      IsMatroidIso M (wheelMatroid r hr) ∨
      ∃ x y : E, ∃ _ : x ≠ y, (M.IsCircuit {x, y} ∨ M.IsCocircuit {x, y}) ∧
        (if h4 : 4 ≤ r then IsMatroidIso (M.cdMinor x y)
           (whirlMatroid (r - 1) (Nat.le_sub_one_of_lt h4))
         else IsMatroidIso (M.cdMinor x y) (uniformMatroid 2 4 (Nat.le_add_left 2 2))) := sorry

theorem has_whirl_minor_iff {r : ℕ} (hr : 3 ≤ r)
    {E : Type} [DecidableEq E] [Fintype E] (M : FinMatroid E) :
    M.HasMinor (whirlMatroid r hr) ↔
      ∃ I₁ I₂ : Finset E, M.IsIndep I₁ ∧ M.IsIndep I₂ ∧ I₁.card = I₂.card ∧
        (I₁ \ I₂).card = r ∧ M.rk (I₁ ∪ I₂) = I₁.card ∧ deltaPair M I₁ I₂ = 2 ^ r - 1 := sorry

theorem wheel_delta_spectrum {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) (hdr : d ≤ r) (m : ℕ) :
    (∃ B₁ ∈ (wheelMatroid r hr).bases, ∃ B₂ ∈ (wheelMatroid r hr).bases,
      (B₁ \ B₂).card = d ∧ deltaPair (wheelMatroid r hr) B₁ B₂ = m) ↔
    (if d ≤ 2 then m = 2 ^ (d - 1)
     else if d < r then m = 2 ^ (d - 1) ∨ m = 2 ^ d - 2
     else m = 2 ^ r - 2) := sorry

theorem whirl_delta_spectrum {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) (hdr : d ≤ r) (m : ℕ) :
    (∃ B₁ ∈ (whirlMatroid r hr).bases, ∃ B₂ ∈ (whirlMatroid r hr).bases,
      (B₁ \ B₂).card = d ∧ deltaPair (whirlMatroid r hr) B₁ B₂ = m) ↔
    (if d = 1 then m = 1
     else if d < r then m = 2 ^ (d - 1) ∨ m = 2 ^ d - 1
     else m = 2 ^ r - 1) := sorry

theorem wheel_question_6_4_refuted {r d : ℕ} (hr : 4 ≤ r) (hd : 2 < d) (hdr : d < r) :
    (∃ B₁ ∈ (wheelMatroid r (Nat.le_of_succ_le hr)).bases,
      ∃ B₂ ∈ (wheelMatroid r (Nat.le_of_succ_le hr)).bases,
      (B₁ \ B₂).card = d) ∧
    ∀ B₁ ∈ (wheelMatroid r (Nat.le_of_succ_le hr)).bases,
      ∀ B₂ ∈ (wheelMatroid r (Nat.le_of_succ_le hr)).bases,
      (B₁ \ B₂).card = d →
      deltaPair (wheelMatroid r (Nat.le_of_succ_le hr)) B₁ B₂ ≠ 2 ^ (d - 2) ∧
      deltaPair (wheelMatroid r (Nat.le_of_succ_le hr)) B₁ B₂ ≠ 2 ^ (d - 1) - 2 := sorry

theorem whirl_question_6_5_refuted {r d : ℕ} (hr : 3 ≤ r) (hd : 1 < d) (hdr : d < r) :
    (∃ B₁ ∈ (whirlMatroid r hr).bases, ∃ B₂ ∈ (whirlMatroid r hr).bases,
      (B₁ \ B₂).card = d) ∧
    ∀ B₁ ∈ (whirlMatroid r hr).bases, ∀ B₂ ∈ (whirlMatroid r hr).bases,
      (B₁ \ B₂).card = d →
      deltaPair (whirlMatroid r hr) B₁ B₂ ≠ 2 ^ (d - 2) ∧
      deltaPair (whirlMatroid r hr) B₁ B₂ ≠ 2 ^ (d - 1) - 1 := sorry

end Arxiv261139094

end
