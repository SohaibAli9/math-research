"""Negative controls. Run beside the two verifiers with python3 -I controls.py."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path

def rejects(file, old, new, function):
    path = Path(__file__).with_name(file)
    src = path.read_text()
    if src.count(old) != 1:
        raise ValueError(old)
    env = {'__name__': 'control'}
    exec(compile(src.replace(old,new),str(path),'exec'),env)
    try:
        with redirect_stdout(StringIO()):
            env[function]()
    except ArithmeticError:
        print('Rejected',file,new)
        return
    raise RuntimeError('Unexpected acceptance of '+new)

rejects('verify51.py','0.58507881967451359318','0.58507881967451359319','main')
rejects('verify51.py','0.58507881967451358914','0.58507881967451358913','main')
rejects('verify51.py','191205709389592268177816','191205709389592268277816','main')
rejects('verify3.py','1.2725583638973314','1.2725583638973315','new')
rejects('verify3.py','1.2725583638973312','1.2725583638973310','old')
