"""Evaluate the leading fixed logical-qubit scores on fresh sphere points."""
import argparse
import json

import numpy as np

from spin_logical import Search


def retest(data,top=8):
    for arity in sorted(set(x['arity'] for x in data)):
        selected = [x for x in data if x['arity']==arity]
        print('n',selected[0]['n'],'arity',arity,'candidates',len(selected),flush=True)
        for x in sorted(selected,key=lambda y:y['threshold'])[:top]:
            p = Search(x,arity,9,999)
            v,frame = np.array(x['v']),np.array(x['frame'])
            roots = [p.verify(v,frame,17,248231+k) for k in range(4)]
            print('basis',x['source'],'mask',x['mask'],'initial',x['threshold'],
                  'mean',np.mean(roots),'spread',max(roots)-min(roots),
                  'first axis',np.round(frame[0],4),flush=True)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files',nargs='+')
    args = parser.parse_args()
    data = []
    for file in args.files:
        with open(file) as f:
            data.extend(json.loads(line) for line in f)
    assert len({x['n'] for x in data})==1
    retest(data)
