# Review guide

Thank you for examining this project. We welcome specific objections to a mathematical step, questions about the formal statement and reproducibility reports. **External mathematical peer review has not yet been obtained.** The [prior reviews](../audits/README.md) record internal AI-assisted work.

## Scope of the first release

For a finite set $X\subseteq\mathbb{R}^2$ with at least two distinct points, is

$$
 S(X) \ge \frac{\sqrt{3}}{2} M(X)
$$

established under the stated definitions? Here $M(X)$ is the Euclidean minimum spanning tree length. The infimum $S(X)$ ranges over $M(Y)$ for *all* finite $Y\supseteq X$. The [paper](../paper/manuscript.pdf) also allows connected unions of finitely many indexed straight segments. An equivalence proof links the two formulations. This review covers only the ordinary bound. The strengthening, equality classification and related uniqueness questions are outside the claim.

## Report a finding

[Open the issue chooser](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/issues/new/choose) or go directly to a form. English and Chinese are welcome. Include a commit or tag. For an article, include the filename and page or lemma number. Issues are public. Redact tokens, account details and private file paths.

| Finding | What will make it possible to check? |
| --- | --- |
| [Mathematical error](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/issues/new?template=01-mathematics.yml) | Identify the first unsupported implication, the available hypotheses and a reason they do not suffice. |
| [Possible counterexample](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/issues/new?template=02-counterexample.yml) | Give checkable coordinates, incidence, labels and all assumptions. Distinguish a numerical lead from a certified strict inequality. |
| [Formal statement or dependency](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/issues/new?template=03-dependency.yml) | Name the declaration or paper-to-code link, reproduce the type or dependency path and explain the discrepancy. |
| [Lean reproduction failure](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/issues/new?template=04-reproduction.yml) | Include the environment, lock verification, first failing command, exit code and a small redacted log. |
| [Literature or attribution](https://github.com/cxd000369-a11y/gilbert-pollak-formal-proof/issues/new?template=05-literature.yml) | Give a stable reference, exact passage, relevant hypotheses and how the result changes the discussion. |

## Suggested review order

1. Read the [independent statement](../lean/GP/Problem.lean) before reading the proof. Is the metric Euclidean? Does every edge count once? Does the set of finite supersets include $X$? Are the extrema and lower bounds genuine?
2. Inspect the [public theorem types](../lean/GP.lean), [network equivalence](../lean/GP/GeometricInf.lean), [guard](../lean/audit/Guard.lean) and [proof map](proof-map.md). Compare the complete sets of tree lengths before taking infima.
3. Check the reduction from a strict violation. Which labels are retained when support coordinates disappear? Does the comparison still permit arbitrary numbers of auxiliary nodes? Does a cut produce strictly fewer groups while covering every label on each piece?
4. Audit both uses of connectivity. In §7.3 identify what survives a motion, then verify (17) at nonzero time. Determine whether the new graph can lose edges. Derive the rank bound with and without a sliding leaf.
5. Check containment in the common face, counting both sides of bridges and extra points on straight boundary segments. Separate the conclusion about boundary points from the exclusion of all interior support points. Compare the distinct Lean argument in §11.4.
6. Expand the terminal and root contributions in (21), checking that the full label partition is used. Recover the original comparison for every finite superset, then pass to the infimum.
7. [Rebuild and replay](reproduction.md) the development. Compare the saved output, the newly computed axiom sets and the dependency graph. A kernel check cannot decide whether a definition captures the intended problem or whether a separate argument in prose is valid.

## Checking a proposed counterexample

For the main inequality it suffices to certify $M(X)\ge b$ and provide a connected competitor of length at most $u$ with $u<(\sqrt{3}/2)b$. A tree of cost $b$ by itself supplies an upper bound on $M(X)$. To justify the needed lower bound, give a minimality certificate such as the path-maximum comparison for all omitted edges. With rounded coordinates explain how errors affect the strict gap. For a lemma, test its own hypotheses, including maximality when required.

## How to distinguish objections

A problem in a paper step deserves investigation even if Lean proves the result by a different route. An incorrect formal definition can undermine interpretation despite a successful build. A network or package error can block reproduction without deciding the mathematics. Please distinguish these cases and cite the earliest point where the evidence differs.

## 中文审阅入口

请先对照 [中文展开稿](../paper/history/GP-178.pdf) 和 [独立题面](../lean/GP/Problem.lean)，再按 [对照表](proof-map.md) 查具体声明。报告问题时请注明提交号、文稿版本、最早出错的步骤和可复查依据。数值例子请给出误差界。请勿在公开 Issue 中附带私人会话、密钥或账号信息。
