# Internal review record

**All reports here are project-internal AI reviews in Chinese. External mathematical peer review remains outstanding.** Separate passes can share model biases, source assumptions and blind spots. A positive assessment records the reasoning of the reviewer at that time. It cannot establish acceptance by the mathematical community.

## Which reports examined what?

| Record | Source and scope | Main points to check |
| --- | --- | --- |
| [Round 1](review-round-1.md) | First final report from the two-round review conversation. Draft 135, §§1–4. | The cut argument and the passage from a strict violation to the velocity hypotheses. Connectivity before and after the motion. This round draws a limited conclusion. |
| [Round 2](review-round-2.md) | Second final report in **the same conversation**. Draft 135, §5 and its interface with round 1. | A single bounded face, repeated edge sides, hull saturation, interior points and the rooted sum. |
| [Core snapshot](core-snapshot.md) | Separate focused review, saved before consulting 178. | Re-derive the core reduction from the frozen text and state which properties survive motion. |
| [Core review with comparison](independent-core-audit.md) | Same focused review after comparing the expanded draft. | Section eight is the comparison. The snapshot and the longer report are two stages of one review. |
| [Full reassessment](reassessment.md) | Additional internal reassessment of the ordinary argument in §§1–5. | Fifteen proof obligations, their dependencies and limits. |

For line references see the [selected lines of 135](../lean/frozen/135-ordinary.md) in source view, [178](../lean/frozen/178.md) and the [change record](../docs/changes.md). Draft numbers in the reports are historical document identifiers. They are unrelated to software versions.

## Editorial handling

The public copies preserve the reasoning and qualifications. Each has a new introductory note and the SHA-256 digest of the corresponding text before public editing. Private page links, conversation links and file identifiers have been removed or replaced by local references. For the longer core review the input is the page body in block order joined by blank lines. The reports use the original section and equation numbers. Some mathematical delimiters display most reliably in source view.

The [earlier partial Lean report](../evidence/historical/section5-history.md) and [full original audit](../evidence/historical/GP-Ordinary-audit.md) are separate technical records. The earlier formal work proved a conditional interface. The later proof constructs the hypotheses in the ordinary setting. See the [formalization guide](../docs/formalization-guide.md) and [external review guide](../docs/review-guide.md).

## 中文说明

以上是项目内部 AI 复核，未获得外部数学同行评审。前两轮同属一个审查会话。独立核心归约审查先保存 135 的判断，再与 178 对照，两份材料只计作一次复核的两个阶段。内部审查与本轮英文稿的编辑核对、Lean 内核检查各自回答不同的问题。请按原件行号和当前代码行号复核实际命题与证明。
