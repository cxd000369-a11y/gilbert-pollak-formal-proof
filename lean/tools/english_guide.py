"""Generate the script-free English edition without changing any Lean source text."""
from pathlib import Path
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]
MARKERS = {
    'lang="zh-CN"': 'lang="en"',
    '一般 GP 证明索引': 'Ordinary GP proof index',
    '模块目录': 'Module directory',
    '问题与结论': 'Statement and result',
    'A　真实生成树': 'A · Spanning trees',
    'B　瓶颈与阈值层': 'B · Bottlenecks and levels',
    'C　全标签费用': 'C · Charges on all labels',
    'D　平面支撑图与弦界': 'D · Planarity and chords',
    'E　试探网络与极值': 'E · Trials and extrema',
    'F　平行重绘与秩': 'F · Parallel motion and rank',
    'G　公共面与真实三角形': 'G · A common face and a tight triangle',
    'G　有根树求和': 'G · Rooted tree sums',
    'H　应用于有限超集': 'H · Finite supersets',
    '回到定理': 'Back to theorem',
    '数学研究': 'Geometric optimization',
    '一般 GP 的形式化证明': 'The Gilbert–Pollak inequality',
    '任意至少含两个互异点的有限平面点集 X 都满足':
        'For any finite set X of at least two distinct points in the Euclidean plane,',
    '。下确界遍历包含 X 的全部有限点集。':
        '. Here M is the minimum spanning tree length and S is the infimum of M over all finite supersets of X.'
        '</p><p class="hint">Project-internal verification with extensive AI assistance. '
        'The work has not received external mathematical peer review.',
    '主定理入口': 'Main theorem',
    '主定理': 'Ordinary inequality',
    '仅依赖 mathlib 的题面': 'Independent mathlib statement',
    '无向生成树表述': 'Undirected graph formulation',
    '一般几何接点': 'Geometric contacts',
    '线段网络与下确界': 'Segment networks and the infimum',
    '共 73 个模块，700 条源码定理。用浏览器查找功能检索名称。展开定理标题即可查看传递公理、直接调用以及从主定理到它的路径。点击同页名称可跳转。':
        '73 modules and 700 named source theorems. Search by name with Ctrl+F or ⌘F. '
        'Expand a theorem heading for its axioms, direct references and a path from the main theorem when one exists. '
        'Every linked name jumps to a location in this file.',
    '“主链”表示出现在 GP.gilbert_pollak 的依赖闭包内。“单列”包括其它对外表述、积分对应及补充证明。直接调用只列具名源码定理，完整记录含定义和库常量，见 evidence/tables。此页离线可读，不使用脚本。':
        '“Main” marks membership in the dependency closure of GP.gilbert_pollak. '
        '“Other” includes equivalent formulations, integral identities and supplementary proofs. '
        'Only named source theorems are listed as direct references. '
        'The evidence/tables directory also covers definitions and library constants. '
        'This guide works offline without scripts.',
    '目录 ↑': 'Directory ↑',
    ' 行　·　': ' lines · ',
    ' 条具名定理': ' named theorems',
    '主链': 'Main',
    '单列': 'Other',
    '私有': 'private',
    '传递公理': 'Transitive axioms',
    '被直接使用于': 'Used directly by',
    '直接使用': 'Uses directly',
    '依赖路径': 'Path from the main theorem',
    '文件开头': 'Start of file',
    '无': 'None',
}


def convert(original):
    source_blocks = re.compile(r'<pre><code>.*?</code></pre>', re.S)
    before = source_blocks.findall(original)
    doc = original
    for cn, en in sorted(MARKERS.items(), key=lambda kv: -len(kv[0])):
        if cn not in doc:
            raise ValueError("Unexpected original guide. Missing marker " + cn)
        doc = doc.replace(cn, en)
    if re.search(r'[\u4e00-\u9fff]', source_blocks.sub('', doc)):
        raise ValueError("Untranslated interface text")
    if source_blocks.findall(doc) != before or not before:
        raise ValueError("Source text changed")
    links = re.compile(r'(?:id|href)="[^"]+"')
    if links.findall(original) != links.findall(doc) or doc.count('<article ') != 700:
        raise ValueError("Broken guide structure")
    if '<script' in doc or 'default-src \'none\'' not in doc:
        raise ValueError("Unexpected active content")
    print("English guide checked.", len(before), "unchanged code blocks, 700 theorems, links identical.")
    return doc


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", action="store_true")
    parser.add_argument("--input", type=Path, default=ROOT / "Guide.html")
    parser.add_argument("--output", type=Path, default=ROOT / "Guide.en.html")
    args = parser.parse_args()
    rendered = convert(args.input.read_bytes().decode()).encode()
    if args.compare:
        if rendered != args.output.read_bytes():
            raise SystemExit("English guide differs")
    else:
        args.output.write_bytes(rendered)
